Theory algebraicOptCmpBlockProofs
Ancestors
  venomInstructionLookup
  algebraicOptCmpChunkProofs algebraicOptCmpLayoutProofs
  venomExecSemantics venomInst venomState list rich_list
  algebraicOptCmpSimulationProofs stateEquiv stateFrame
  algebraicOptCmpCoherenceProofs algebraicOptCmpStepProofs
  algebraicOptCmpScanProofs algebraicOptDefs dfgDefs venomFnScheduleRunner
  irSupply pred_set alist

Theorem ao_cmp_exec_chunk_index:
  !chunk fuel ctx s u.
    ao_cmp_exec_chunk fuel ctx chunk s = OK u ==>
    u.vs_inst_idx = s.vs_inst_idx + LENGTH chunk
Proof
  Induct >> simp[ao_cmp_exec_chunk_def] >> rpt gen_tac >>
  Cases_on `step_inst fuel ctx h s` >> simp[] >> strip_tac >>
  first_x_assum drule >> simp[]
QED

(* Suffix induction is independent of how the comparator actions were found. *)
Theorem ao_cmp_instruction_boundary:
  !fn fs rs ins supply ns supply' inst ignored flipped fuel ctx s t insts.
    ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) /\
    set insts SUBSET set (fn_insts fn) /\
    ao_cmp_flip_scan (dfg_build_function fn) insts = (fs,rs,ins) /\
    ao_name_inserts_supply supply ins = (ns,supply') /\
    ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
    ignored = set supply'.irs_used_vars DIFF set supply.irs_used_vars /\
    flipped = ao_cmp_flipped (dfg_build_function fn) insts fs /\
    MEM inst (fn_insts fn) /\
    ((inst.inst_opcode = ISZERO \/ inst.inst_opcode = ASSERT) ==>
      LENGTH inst.inst_operands = 1) /\
    ao_cmp_state_rel ignored flipped s t /\
    s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb ==>
    (?e. step_inst fuel ctx inst s = Error e) \/
    lift_result
      (\u v. ao_cmp_state_rel ignored flipped u v /\
        u.vs_current_bb = v.vs_current_bb /\ u.vs_prev_bb = v.vs_prev_bb)
      (execution_equiv UNIV) (execution_equiv UNIV)
      (step_inst fuel ctx inst s)
      (if is_terminator inst.inst_opcode then step_inst fuel ctx inst t
       else ao_cmp_exec_chunk fuel ctx (ao_cmp_flip_apply_inst fs rs ns inst) t)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `ALOOKUP fs inst.inst_id <> NONE \/ MEM inst.inst_id rs \/
    ALOOKUP ns inst.inst_id <> NONE`
  >- (drule_all ao_cmp_selected_chunk_shape >> strip_tac >>
      simp[] >> irule ao_cmp_selected_chunk >> metis_tac[]) >>
  `ao_cmp_flip_apply_inst fs rs ns inst = [inst]` by
    (irule ao_cmp_untouched_apply >> gvs[]) >>
  `DISJOINT (set (operand_vars inst.inst_operands)) flipped /\
   DISJOINT (set inst.inst_outputs) flipped` by
    (gvs[] >> irule ao_cmp_untouched_vars >> gvs[] >> metis_tac[]) >>
  `DISJOINT (set (inst_ir_vars inst)) ignored` by
    (gvs[] >> irule ao_cmp_ignored_inst_vars >> metis_tac[]) >>
  `(?e. step_inst fuel ctx inst s = Error e) \/
    lift_result
      (\u v. ao_cmp_state_rel ignored flipped u v /\
        u.vs_current_bb = v.vs_current_bb /\ u.vs_prev_bb = v.vs_prev_bb)
      (execution_equiv UNIV) (execution_equiv UNIV)
      (step_inst fuel ctx inst s) (step_inst fuel ctx inst t)` by
    (irule ao_cmp_step >> simp[] >>
     gvs[DISJOINT_ALT, inst_ir_vars_def, inst_uses_def,
       passSharedDefsTheory.MEM_operand_vars_eq_Var,
       EVERY_MEM] >> metis_tac[])
  >- metis_tac[] >>
  Cases_on `is_terminator inst.inst_opcode` >- (gvs[] >> metis_tac[]) >>
  simp[ao_cmp_exec_chunk_single] >>
  Cases_on `step_inst fuel ctx inst s` >>
  Cases_on `step_inst fuel ctx inst t` >> gvs[lift_result_def] >>
  qpat_x_assum `ao_cmp_state_rel _ _ _ _` mp_tac >>
  simp_tac (srw_ss()) [ao_cmp_state_rel_def, execution_frame_updates, lookup_var_def] >>
  metis_tac[]
QED
