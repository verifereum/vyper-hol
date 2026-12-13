(* Oracle-parametric execution of one annotated edge split. *)
Theory o2CfgNormOneSplit
Ancestors
  o2CfgNormCut o2CfgNormPrimitive o2CfgNormCallOracle o2CfgNormShape o2DataLayout
  o2CfgNormFramePrefix contextCodegenRel
  o1PassLift o1FrameLockstep cfgNormSupplySim cfgNormSupplyProofs
  venomExecSemantics venomExecProofs venomExecProps venomInstProps venomInstProofs1
  venomFnInstsProofs venomWf venomWfProps venomInst venomState stateFrame
  simplifyCfgReferences simplifyCfgStruct passSimulationDefs irSupply
  finite_map list option arithmetic venomFnScheduleRunner

Definition o2_same_body_control_def:
  o2_same_body_control s u <=>
    u.vs_current_bb = s.vs_current_bb /\ u.vs_inst_idx = s.vs_inst_idx /\
    u.vs_prev_bb = s.vs_prev_bb /\ u.vs_labels = s.vs_labels /\
    u.vs_halted = s.vs_halted
End

Definition o2_body_step_agree_def:
  o2_body_step_agree f s t u v <=>
    supply_state_agree f u (v with vs_labels := u.vs_labels) /\
    o2_same_body_control s u /\ o2_same_body_control t v
End

Theorem o2_return_controls[local]:
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s w)) = SOME u ==>
  o2_same_body_control s u
Proof
  disch_tac >>
  mp_tac (Q.ISPEC `\s:venom_state.
     (s.vs_current_bb,s.vs_inst_idx,s.vs_prev_bb,s.vs_labels,s.vs_halted)`
     bind_outputs_preserves) >>
  simp[update_var_def] >> disch_then drule >>
  Cases_on `ret.iret_adopt_fmp` >>
  simp[o2_same_body_control_def, adopt_return_fmp_def, merge_callee_state_def]
QED

Theorem o2_bind_outputs_label_update[local]:
  bind_outputs outs vals (s with vs_labels := m) =
  OPTION_MAP (\u. u with vs_labels := m) (bind_outputs outs vals s)
Proof
  simp[bind_outputs_def] >> Cases_on `LENGTH outs = LENGTH vals` >> simp[] >>
  qspec_tac (`ZIP (outs,vals)`, `kvs`) >> qid_spec_tac `s` >>
  Induct_on `kvs` >> simp[] >> gen_tac >> PairCases_on `h` >> simp[] >>
  strip_tac >> first_x_assum (qspec_then `update_var h0 h1 s` mp_tac) >>
  simp[update_var_def]
QED

Theorem o2_return_bind_labels[local]:
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state (s with vs_labels := m) w)) =
  OPTION_MAP (\u. u with vs_labels := m)
    (bind_outputs outs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state s w)))
Proof
  `adopt_return_fmp ret (merge_callee_state (s with vs_labels := m) w) =
   adopt_return_fmp ret (merge_callee_state s w) with vs_labels := m` by
    (Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  simp[o2_bind_outputs_label_update]
QED

Theorem o2_invoke_result_pair[local]:
  supply_state_agree f s (t with vs_labels := s.vs_labels) ==>
  let a = invoke_result outs s (result_with_labels s.vs_labels r);
      b = invoke_result outs t (result_with_labels t.vs_labels r) in
  (terminates a \/ terminates b) ==>
  o2_cut_result_rel (o2_body_step_agree f s t) a b
Proof
  `!x w m. merge_callee_state x (w with vs_labels := m) = merge_callee_state x w` by
    simp[merge_callee_state_def] >>
  Cases_on `r` >> simp[invoke_result_def, result_with_labels_def, terminates_def]
  >- simp[o2_cut_result_rel_def, frame_result_rel_def, result_with_labels_def]
  >- simp[o2_cut_result_rel_def, frame_result_rel_def, result_with_labels_def] >>
  strip_tac >> rename1 `i.iret_values` >>
  Cases_on `bind_outputs outs i.iret_values
    (adopt_return_fmp i (merge_callee_state s v))`
  >- (fs[bind_outputs_def] >> simp[terminates_def]) >>
  rename1 `bind_outputs _ _ _ = SOME u` >>
  `?z. bind_outputs outs i.iret_values
       (adopt_return_fmp i (merge_callee_state (t with vs_labels := s.vs_labels) v)) = SOME z /\
       supply_state_agree f u z` by
    metis_tac[supply_return_agree, supply_state_agree_sym] >>
  qpat_x_assum `bind_outputs _ _ (adopt_return_fmp _ (merge_callee_state (t with vs_labels := _) _)) = SOME z`
    mp_tac >> simp[o2_return_bind_labels] >>
  Cases_on `bind_outputs outs i.iret_values
    (adopt_return_fmp i (merge_callee_state t v))` >> simp[] >>
  strip_tac >> simp[o2_body_step_agree_def] >>
  `u.vs_labels = s.vs_labels` by metis_tac[o2_return_controls, o2_same_body_control_def] >>
  simp[] >> metis_tac[o2_return_controls]
QED

Theorem o2_invoke_step_pair:
  i.inst_opcode = INVOKE /\
  supply_state_agree f s (t with vs_labels := s.vs_labels) /\
  (!op. MEM op (inst_value_operands i) ==> eval_operand op s = eval_operand op t) ==>
  (terminates (o2_oracle_step oracle i s) \/ terminates (o2_oracle_step oracle i t)) ==>
  o2_cut_result_rel (o2_body_step_agree f s t)
    (o2_oracle_step oracle i s) (o2_oracle_step oracle i t)
Proof
  strip_tac >> simp[o2_oracle_step_def] >>
  Cases_on `decode_invoke i` >- simp[terminates_def] >>
  rename1 `decode_invoke i = SOME d` >> PairCases_on `d` >>
  `i.inst_operands = Label d0 :: d1` by
    gvs[decode_invoke_def, AllCaseEqs()] >>
  `eval_operands d1 s = eval_operands d1 t` by
    (irule eval_operands_agree >> fs[inst_value_operands_def]) >>
  `execution_frame (s with vs_labels := FEMPTY) =
     execution_frame (t with vs_labels := FEMPTY)` by
    fs[supply_state_agree_def, execution_frame_def,
       venom_state_component_equality] >>
  Cases_on `eval_operands d1 t` >> simp[]
  >- (Cases_on `oracle d0 NONE (execution_frame (t with vs_labels := FEMPTY))` >>
      simp[terminates_def]) >>
  strip_tac >> irule (SIMP_RULE bool_ss [LET_THM] o2_invoke_result_pair) >> simp[]
QED

Theorem o2_oracle_invoke_ok[local]:
  i.inst_opcode = INVOKE /\ o2_oracle_step oracle i s = OK u ==>
  ?ret w. bind_outputs i.inst_outputs ret.iret_values
            (adopt_return_fmp ret (merge_callee_state s w)) = SOME u
Proof
  strip_tac >> qpat_x_assum `o2_oracle_step _ _ _ = _` mp_tac >>
  simp[o2_oracle_step_def] >> Cases_on `decode_invoke i` >> simp[] >>
  rename1 `decode_invoke i = SOME p` >> PairCases_on `p` >>
  Cases_on `eval_operands p1 s` >> simp[] >>
  Cases_on `oracle p0 (eval_operands p1 s) (execution_frame (s with vs_labels := FEMPTY))` >>
  gvs[invoke_result_def, result_with_labels_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem o2_prefix_oracle_step[local]:
  wf_function f /\ fn_inst_wf f /\ supply_prefix_defined f s /\
  MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  i = EL s.vs_inst_idx bb.bb_instructions /\
  ~is_terminator i.inst_opcode /\ o2_oracle_step oracle i s = OK u ==>
  supply_prefix_defined f (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> Cases_on `i.inst_opcode = INVOKE`
  >- (drule_all o2_oracle_invoke_ok >> strip_tac >>
      irule supply_prefix_defined_return >> metis_tac[]) >>
  `step_inst 0 ARB i s = OK u` by fs[o2_oracle_step_def, step_inst_non_invoke] >>
  irule supply_prefix_defined_step >> metis_tac[]
QED

Theorem o2_exec_unroll[local]:
  get_instruction bb s.vs_inst_idx = SOME i ==>
  o2_oracle_exec oracle bb s =
    o2_exec_dispatch (is_terminator i.inst_opcode)
      (\u. o2_oracle_exec oracle bb (u with vs_inst_idx := SUC s.vs_inst_idx))
      (o2_oracle_step oracle i s)
Proof
  strip_tac >> simp[Once o2_oracle_exec_def, SimpLHS] >>
  Cases_on `o2_oracle_step oracle i s` >> simp[o2_exec_dispatch_def]
QED

Theorem o2_cut_result_rel_mono:
  o2_cut_result_rel R a b ==> (!u v. R u v ==> R' u v) ==>
  o2_cut_result_rel R' a b
Proof
  Cases_on `a` >> Cases_on `b` >> simp[o2_cut_result_rel_def]
QED

Theorem o2_exec_dispatch_pair[local]:
  o2_cut_result_rel
    (\u v. if final then ~u.vs_halted /\ ~v.vs_halted /\ R u v
           else body_rel u v) a b /\
  (!u v. a = OK u /\ b = OK v /\ ~final /\ body_rel u v /\
         (terminates (next u) \/ terminates (next' v)) ==>
         o2_cut_result_rel R (next u) (next' v)) /\
  (terminates (o2_exec_dispatch final next a) \/
   terminates (o2_exec_dispatch final next' b)) ==>
  o2_cut_result_rel R (o2_exec_dispatch final next a) (o2_exec_dispatch final next' b)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  Cases_on `?u. a = OK u`
  >- (gvs[] >> Cases_on `final` >> fs[o2_exec_dispatch_def]) >>
  `!v. b <> OK v` by (qx_gen_tac `v` >> CCONTR_TAC >> gvs[]) >>
  `o2_exec_dispatch final next a = a` by
    (Cases_on `a` >> gvs[o2_exec_dispatch_def]) >>
  `o2_exec_dispatch final next' b = b` by
    (Cases_on `b` >> gvs[o2_exec_dispatch_def]) >>
  fs[o2_cut_result_rel_terminal]
QED

(* The aligned-body induction is independent of how each paired instruction
   establishes its local relation. The only recursive case consumes one index. *)
Theorem o2_oracle_exec_zip:
  LENGTH bb'.bb_instructions = LENGTH bb.bb_instructions /\
  (!s t. body_rel s t ==> s.vs_inst_idx = t.vs_inst_idx) /\
  (!s t i j. body_rel s t /\ get_instruction bb s.vs_inst_idx = SOME i /\
                     get_instruction bb' t.vs_inst_idx = SOME j ==>
     i.inst_opcode = j.inst_opcode /\
     ((terminates (o2_oracle_step oracle i s) \/ terminates (o2_oracle_step oracle j t)) ==>
      o2_cut_result_rel
        (\u v. if is_terminator i.inst_opcode then ~u.vs_halted /\ ~v.vs_halted /\ R u v
               else body_rel (u with vs_inst_idx := SUC s.vs_inst_idx)
                      (v with vs_inst_idx := SUC t.vs_inst_idx))
        (o2_oracle_step oracle i s) (o2_oracle_step oracle j t))) ==>
  !s t. body_rel s t /\
        (terminates (o2_oracle_exec oracle bb s) \/ terminates (o2_oracle_exec oracle bb' t)) ==>
        o2_cut_result_rel R (o2_oracle_exec oracle bb s) (o2_oracle_exec oracle bb' t)
Proof
  strip_tac >> gen_tac >> measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt gen_tac >> disch_tac >> gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `s.vs_inst_idx = t.vs_inst_idx` by metis_tac[] >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions`
  >- (`?i j. get_instruction bb s.vs_inst_idx = SOME i /\
             get_instruction bb' t.vs_inst_idx = SOME j` by simp[get_instruction_def] >>
      qpat_assum `!a b i j. _` (drule_all_then strip_assume_tac) >>
      `!u v. o2_oracle_step oracle i s = OK u /\
         o2_oracle_step oracle j t = OK v /\ ~is_terminator j.inst_opcode /\
         body_rel (u with vs_inst_idx := SUC s.vs_inst_idx)
                  (v with vs_inst_idx := SUC t.vs_inst_idx) /\
         (terminates (o2_oracle_exec oracle bb (u with vs_inst_idx := SUC s.vs_inst_idx)) \/
          terminates (o2_oracle_exec oracle bb' (v with vs_inst_idx := SUC t.vs_inst_idx))) ==>
         o2_cut_result_rel R
           (o2_oracle_exec oracle bb (u with vs_inst_idx := SUC s.vs_inst_idx))
           (o2_oracle_exec oracle bb' (v with vs_inst_idx := SUC t.vs_inst_idx))` by
        (rpt gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
         first_x_assum irule >> simp[] >> decide_tac) >>
      imp_res_tac o2_exec_unroll >> fs[] >>
      irule o2_exec_dispatch_pair >> simp[] >>
      qexists_tac `\u v. body_rel (u with vs_inst_idx := SUC t.vs_inst_idx)
                                  (v with vs_inst_idx := SUC t.vs_inst_idx)` >>
      simp[] >> metis_tac[o2_exec_dispatch_step_terminates]) >>
  `!b p. ~(p.vs_inst_idx < LENGTH b.bb_instructions) ==>
         o2_oracle_exec oracle b p = Error "block not terminated"` by
    simp[Once o2_oracle_exec_def, get_instruction_def] >>
  `o2_oracle_exec oracle bb s = Error "block not terminated" /\
   o2_oracle_exec oracle bb' t = Error "block not terminated"` by simp[] >>
  gvs[terminates_def]
QED

Theorem o2_iter_exit_pair:
  o2_cut_result_rel (\s t. ~s.vs_halted /\ ~t.vs_halted /\ R s t) a b ==>
  o2_cut_result_rel R (o2_iter_exit a) (o2_iter_exit b)
Proof
  Cases_on `a` >> Cases_on `b` >>
  simp[o2_iter_exit_def, o2_cut_result_rel_def, frame_result_rel_def,
       result_with_labels_def] >> strip_tac >> simp[]
QED

Theorem o2_prefix_last_outputs[local]:
  wf_function f /\ fn_inst_wf f /\ MEM bb f.fn_blocks /\
  bb.bb_label = s.vs_current_bb /\ supply_prefix_defined f s /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  is_terminator (EL s.vs_inst_idx bb.bb_instructions).inst_opcode ==>
  !i v. MEM i bb.bb_instructions /\ MEM v i.inst_outputs ==> v IN FDOM s.vs_vars
Proof
  strip_tac >>
  `bb_well_formed bb` by fs[wf_function_def] >>
  `s.vs_inst_idx = LENGTH bb.bb_instructions - 1` by
    (fs[bb_well_formed_def] >> metis_tac[PRE_SUB1]) >>
  rpt strip_tac >>
  `?k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i` by metis_tac[MEM_EL] >>
  Cases_on `k = s.vs_inst_idx`
  >- (`inst_wf i` by metis_tac[fn_inst_wf_def] >>
      `i.inst_outputs = []` by metis_tac[terminator_no_outputs] >> fs[]) >>
  `k < s.vs_inst_idx` by decide_tac >>
  fs[supply_prefix_defined_def] >> metis_tac[]
QED

Theorem o2_jump_entry_defined[local]:
  fn_cfg_edge f s.vs_current_bb l /\ supply_entry_defined f s /\
  (!bb i v. MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
            MEM i bb.bb_instructions /\ MEM v i.inst_outputs ==> v IN FDOM s.vs_vars) ==>
  supply_entry_defined f (jump_to l s)
Proof
  simp[supply_entry_defined_def, strict_dom_vars_defined_def, jump_to_def] >>
  strip_tac >> conj_tac >- metis_tac[fn_reachable_step] >>
  rpt strip_tac >> Cases_on `d_bb.bb_label = s.vs_current_bb`
  >- metis_tac[] >> metis_tac[fn_dominates_predecessor]
QED

Theorem o2_forward_vars_ready[local]:
  wf_function f /\ wf_ssa f /\ ir_supply_covers_fn sr f /\
  MEM pred f.fn_blocks /\ MEM target f.fn_blocks /\
  strict_dom_vars_defined f s /\ pred.bb_label = s.vs_current_bb /\
  (!i v. MEM i pred.bb_instructions /\ MEM v i.inst_outputs ==> v IN FDOM s.vs_vars) ==>
  EVERY (\x. MEM x sr.irs_used_vars /\ IS_SOME (lookup_var x (jump_to l s)))
    (nub (phi_vars_needing_forward pred.bb_label pred target.bb_instructions))
Proof
  strip_tac >>
  `EVERY (\x. MEM x sr.irs_used_vars) (block_ir_vars target)` by
    (gvs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def, list_subset_def, EVERY_MEM,
         irSupplyTheory.fn_ir_vars_def] >> metis_tac[MEM_FLAT, MEM_MAP]) >>
  drule EVERY_phi_vars_needing_forward_covered >>
  disch_then (qspecl_then [`pred.bb_label`, `pred`] assume_tac) >>
  fs[EVERY_MEM, MEM_nub] >>
  simp[EVERY_MEM, MEM_nub, lookup_var_def, jump_to_def, FLOOKUP_DEF] >>
  rpt strip_tac >>
  `x IN FDOM s.vs_vars` suffices_by simp[] >>
  `def_available_at f pred NONE x` by metis_tac[phi_forward_sources_available] >>
  fs[def_available_at_def] >>
  Cases_on `def_bb.bb_label = s.vs_current_bb`
  >- (`def_bb = pred` by metis_tac[same_label_same_block] >> metis_tac[]) >>
  fs[strict_dom_vars_defined_def] >> metis_tac[]
QED

Definition o2_split_body_def:
  o2_split_body f bb m n s t <=>
    s.vs_current_bb = bb.bb_label /\ t.vs_current_bb = bb.bb_label /\
    s.vs_inst_idx = t.vs_inst_idx /\
    phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
    s.vs_labels = m /\ t.vs_labels = n /\ ~s.vs_halted /\ ~t.vs_halted /\
    supply_state_agree f s (t with vs_labels := m) /\ supply_prefix_defined f s
End

Definition o2_split_exit_def:
  o2_split_exit oracle f g m e n u v <=>
    ~u.vs_halted /\ ~v.vs_halted /\
    ((MEM v.vs_current_bb (fn_labels f) /\ o2_split_cut f m e n u v) \/
     (~MEM v.vs_current_bb (fn_labels f) /\
      ?w. o2_oracle_iter oracle g v = OK w /\ MEM w.vs_current_bb (fn_labels f) /\
          o2_split_cut f m e n u w))
End

Theorem o2_edge_wf[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n ==>
  o2_cfg_split_shape (sr,f) e (tr,g) /\ wf_function f /\ fn_inst_wf f /\ wf_ssa f /\
  ir_supply_covers_fn sr f /\ MEM e.ocs_pred f.fn_blocks /\ MEM e.ocs_target f.fn_blocks
Proof
  simp[o2_cfg_split_edge_def, o2_cfg_split_shape_def, supply_norm_inv_def]
QED

Theorem o2_source_jump_edge[local]:
  wf_function f /\ MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
  is_terminator i.inst_opcode /\ MEM (Label l) i.inst_operands ==>
  fn_cfg_edge f bb.bb_label l /\ MEM l (fn_labels f)
Proof
  strip_tac >> `bb_well_formed bb` by fs[wf_function_def] >>
  `MEM l (bb_succs bb)` by metis_tac[bb_terminator_label_successor] >>
  fs[wf_function_def, fn_succs_closed_def] >>
  metis_tac[fn_cfg_edge_member_label]
QED

Theorem o2_split_body_jump_exit[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ MEM bb f.fn_blocks /\
  o2_split_body f bb m n s t /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  i = EL s.vs_inst_idx bb.bb_instructions /\ is_terminator i.inst_opcode /\
  MEM (Label l) i.inst_operands /\
  supply_state_agree f (jump_to l s)
    (jump_to (if bb.bb_label = e.ocs_pred.bb_label /\ l = e.ocs_target.bb_label
              then e.ocs_forward.bb_label else l) t with vs_labels := m) ==>
  o2_split_exit oracle f g m e n (jump_to l s)
    (jump_to (if bb.bb_label = e.ocs_pred.bb_label /\ l = e.ocs_target.bb_label
              then e.ocs_forward.bb_label else l) t)
Proof
  strip_tac >> drule_then strip_assume_tac o2_edge_wf >>
  `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
  drule_all o2_source_jump_edge >> strip_tac >>
  fs[o2_split_body_def] >>
  `!j x. MEM j bb.bb_instructions /\ MEM x j.inst_outputs ==> x IN FDOM s.vs_vars` by
    metis_tac[o2_prefix_last_outputs] >>
  `supply_entry_defined f (jump_to l s)` by
    (irule o2_jump_entry_defined >> fs[supply_prefix_defined_def] >>
     metis_tac[same_label_same_block]) >>
  Cases_on `bb.bb_label = e.ocs_pred.bb_label /\ l = e.ocs_target.bb_label`
  >- (drule_then assume_tac o2_split_forward_fresh >>
      simp[jump_to_def, o2_split_exit_def] >>
      `bb = e.ocs_pred` by metis_tac[same_label_same_block] >>
      `EVERY (\x. MEM x sr.irs_used_vars /\ IS_SOME (lookup_var x (jump_to l s)))
        (nub (phi_vars_needing_forward e.ocs_pred.bb_label e.ocs_pred
                                      e.ocs_target.bb_instructions))` by
        (irule o2_forward_vars_ready >> fs[supply_prefix_defined_def, supply_entry_defined_def] >>
         metis_tac[]) >>
      `?w. o2_oracle_iter oracle g (jump_to e.ocs_forward.bb_label t) = OK w /\
           w.vs_inst_idx = 0 /\ o2_split_cut f m e n (jump_to l s) w` by
        (irule o2_split_cut_forward >> gvs[jump_to_def] >>
         qexistsl_tac [`sr`, `tr`] >> simp[]) >>
      qexists_tac `w` >> gvs[jump_to_def, o2_split_cut_def]) >>
  simp[jump_to_def, o2_split_exit_def] >>
  `o2_split_cut f m e n (jump_to l s) (jump_to l t)` by
    (irule o2_split_cut_other >> gvs[jump_to_def]) >>
  gvs[jump_to_def]
QED

Theorem o2_edge_value_operands[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
  supply_state_agree f s (t with vs_labels := m) /\ s.vs_labels = m /\ t.vs_labels = n ==>
  (!op. MEM op (inst_value_operands i) /\ MEM op i.inst_operands ==>
        eval_operand op s = eval_operand op t) /\
  ~MEM (Label e.ocs_target.bb_label) (inst_value_operands i)
Proof
  strip_tac >> `MEM i (fn_insts f)` by metis_tac[MEM_fn_insts] >>
  `MEM e.ocs_target.bb_label (fn_labels f)` by
    (drule_then strip_assume_tac o2_edge_wf >> simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  fs[o2_cfg_split_edge_def, o2_cfg_reads_def, o2_cfg_maps_def] >> conj_tac
  >- (rpt strip_tac >> irule o2_eval_operand_agree >> simp[] >> conj_tac
      >- (rpt strip_tac >> gvs[pred_setTheory.IN_APP] >> metis_tac[]) >>
      qexists_tac `f` >> simp[] >> metis_tac[supply_operand_in_fn]) >>
  metis_tac[]
QED

Theorem o2_plain_oracle_step[local]:
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
  ~MEM i.inst_opcode [JMP; JNZ; DJMP] /\
  supply_state_agree f s (t with vs_labels := s.vs_labels) /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
  (!x. MEM (Var x) i.inst_operands ==> MEM x (irSupply$fn_ir_vars f)) /\
  (!op. MEM op (inst_value_operands i) ==> eval_operand op s = eval_operand op t) ==>
  (terminates (o2_oracle_step oracle i s) \/ terminates (o2_oracle_step oracle i t)) ==>
  o2_cut_result_rel (\u v. o2_body_step_agree f s t u v /\ ~is_terminator i.inst_opcode)
    (o2_oracle_step oracle i s) (o2_oracle_step oracle i t)
Proof
  strip_tac >>
  `inst_value_operands i = i.inst_operands` by
    (Cases_on `i.inst_opcode` >> fs[inst_value_operands_def]) >>
  gvs[MEM] >> simp[o2_oracle_step_def] >>
  mp_tac (Q.INST [`fn` |-> `f`, `i` |-> `i`, `s` |-> `s`, `t` |-> `t`]
    o2_relabel_base_step) >> simp[] >>
  disch_then (fn th => disch_then (mp_tac o MATCH_MP th)) >>
  disch_then (irule o MATCH_MP o2_cut_result_rel_mono) >>
  simp[o2_body_step_agree_def, o2_same_body_control_def] >> metis_tac[]
QED

Theorem o2_split_body_progress[local]:
  wf_function f /\ fn_inst_wf f /\ MEM bb f.fn_blocks /\
  o2_split_body f bb m n s t /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  i = EL s.vs_inst_idx bb.bb_instructions /\ ~is_terminator i.inst_opcode /\
  o2_oracle_step oracle i s = OK u /\ o2_body_step_agree f s t u v ==>
  o2_split_body f bb m n (u with vs_inst_idx := SUC s.vs_inst_idx)
                         (v with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> fs[o2_split_body_def] >>
  `supply_prefix_defined f (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule o2_prefix_oracle_step >> simp[] >>
     qexistsl_tac [`bb`, `oracle`] >> gvs[]) >>
  gvs[o2_body_step_agree_def, o2_same_body_control_def] >>
  qpat_assum `supply_state_agree f u _`
    (mp_tac o Q.INST [`i` |-> `SUC t.vs_inst_idx`, `j` |-> `SUC t.vs_inst_idx`] o
      MATCH_MP (iffRL supply_state_agree_inst_idx)) >> simp[]
QED

Theorem o2_cut_result_rel_continue[local]:
  o2_cut_result_rel body_rel a b /\
  (!u v. a = OK u /\ body_rel u v ==> R u v) ==>
  o2_cut_result_rel R a b
Proof
  Cases_on `a` >> Cases_on `b` >> simp[o2_cut_result_rel_def]
QED

Theorem o2_oracle_jump_steps:
  supply_state_agree f s (t with vs_labels := s.vs_labels) /\
  s.vs_current_bb = t.vs_current_bb /\ o2_jump_operands move i j s t /\
  i.inst_opcode <> INVOKE /\ j.inst_opcode <> INVOKE /\
  (terminates (o2_oracle_step oracle i s) \/ terminates (o2_oracle_step oracle j t)) ==>
  ?l. MEM (Label l) i.inst_operands /\
      o2_oracle_step oracle i s = OK (jump_to l s) /\
      o2_oracle_step oracle j t = OK (jump_to (move l) t) /\
      supply_state_agree f (jump_to l s) (jump_to (move l) t with vs_labels := s.vs_labels)
Proof
  simp[o2_oracle_step_def] >> strip_tac >>
  metis_tac[o2_relabel_jump_step]
QED

Theorem o2_split_jump_pair[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ MEM bb f.fn_blocks /\
  o2_split_body f bb m n s t /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  i = EL s.vs_inst_idx bb.bb_instructions /\
  j = EL s.vs_inst_idx (o2_split_image e bb).bb_instructions /\
  MEM i.inst_opcode [JMP; JNZ; DJMP] /\ i.inst_opcode = j.inst_opcode /\
  (!op. MEM op (inst_value_operands i) ==> eval_operand op s = eval_operand op t) ==>
  (terminates (o2_oracle_step oracle i s) \/ terminates (o2_oracle_step oracle j t)) ==>
  o2_cut_result_rel (\u v. ~u.vs_halted /\ ~v.vs_halted /\ o2_split_exit oracle f g m e n u v)
    (o2_oracle_step oracle i s) (o2_oracle_step oracle j t)
Proof
  strip_tac >> qpat_assum `o2_split_body _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2_split_body_def]) >>
  `o2_jump_operands
     (\l. if bb.bb_label = e.ocs_pred.bb_label /\ l = e.ocs_target.bb_label
          then e.ocs_forward.bb_label else l) i j s t` by
    (irule o2_split_jump_operands >> simp[GSYM o2_split_image_def] >> conj_tac
     >- (qexists_tac `s.vs_inst_idx` >> simp[]) >>
     qexistsl_tac [`P`, `f`, `g`, `sr`, `tr`] >> simp[]) >>
  `i.inst_opcode <> INVOKE /\ j.inst_opcode <> INVOKE /\ is_terminator i.inst_opcode` by
    fs[is_terminator_def, MEM] >>
  disch_tac >>
  `supply_state_agree f s (t with vs_labels := s.vs_labels) /\
   s.vs_current_bb = t.vs_current_bb` by simp[] >>
  drule_all_then strip_assume_tac o2_oracle_jump_steps >> gvs[] >>
  irule o2_split_body_jump_exit >> simp[is_terminator_def] >>
  qexistsl_tac [`P`, `sr`, `tr`] >> simp[]
QED

Theorem o2_split_aligned_step[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ MEM bb f.fn_blocks /\
  o2_split_body f bb m n s t /\ get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction (o2_split_image e bb) t.vs_inst_idx = SOME j ==>
  i.inst_opcode = j.inst_opcode /\
  ((terminates (o2_oracle_step oracle i s) \/ terminates (o2_oracle_step oracle j t)) ==>
   o2_cut_result_rel
     (\u v. if is_terminator i.inst_opcode then
        ~u.vs_halted /\ ~v.vs_halted /\ o2_split_exit oracle f g m e n u v
      else o2_split_body f bb m n (u with vs_inst_idx := SUC s.vs_inst_idx)
                                   (v with vs_inst_idx := SUC t.vs_inst_idx))
     (o2_oracle_step oracle i s) (o2_oracle_step oracle j t))
Proof
  strip_tac >> drule_then strip_assume_tac o2_edge_wf >>
  qpat_assum `o2_split_body _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2_split_body_def]) >>
  fs[get_instruction_def, AllCaseEqs()] >>
  `i = EL s.vs_inst_idx bb.bb_instructions /\
   j = EL s.vs_inst_idx (o2_split_image e bb).bb_instructions` by metis_tac[] >>
  qpat_x_assum `EL _ bb.bb_instructions = i` kall_tac >>
  qpat_x_assum `EL _ (o2_split_image e bb).bb_instructions = j` kall_tac >>
  `i.inst_opcode = j.inst_opcode` by
    simp[o2_split_image_def, supply_block_image_index] >>
  `bb_well_formed bb /\ MEM i bb.bb_instructions` by
    (fs[wf_function_def] >> metis_tac[EL_MEM]) >>
  `i.inst_opcode <> PHI` by metis_tac[supply_body_non_phi] >>
  drule_all o2_edge_value_operands >> strip_tac >>
  `!op. MEM op (inst_value_operands i) ==> eval_operand op s = eval_operand op t` by
    metis_tac[value_operands_subset] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `MEM i.inst_opcode [JMP; JNZ; DJMP]`
  >- (`is_terminator i.inst_opcode` by fs[is_terminator_def, MEM] >>
      qpat_assum `is_terminator i.inst_opcode`
        (fn th => pure_rewrite_tac [th, COND_CLAUSES]) >>
      disch_tac >> irule o2_split_jump_pair >> simp[] >>
      metis_tac[]) >>
  `j = i` by
    (Cases_on `i.inst_opcode = INVOKE`
     >- (`~is_terminator (EL s.vs_inst_idx bb.bb_instructions).inst_opcode` by
           metis_tac[is_terminator_def] >>
         gvs[o2_split_image_def, supply_block_image_body_index]) >>
     `supply_inst_image e.ocs_pred.bb_label e.ocs_target.bb_label e.ocs_forward.bb_label
        e.ocs_repls i j` by simp[o2_split_image_def, supply_block_image_index_image] >>
     metis_tac[o2_plain_inst_image, MEM]) >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >> disch_tac >>
  Cases_on `i.inst_opcode = INVOKE` >- suspend "invoke" >>
  suspend "primitive"
QED

Resume o2_split_aligned_step[invoke]:
  `~is_terminator i.inst_opcode` by simp[is_terminator_def] >> simp[] >>
  irule o2_cut_result_rel_continue >>
  qexists_tac `o2_body_step_agree f s t` >> reverse conj_tac
  >- (irule o2_invoke_step_pair >> simp[] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (strip_assume_tac) >>
  `o2_split_body f bb m n (u with vs_inst_idx := SUC s.vs_inst_idx)
                          (v with vs_inst_idx := SUC t.vs_inst_idx)` suffices_by simp[] >>
  irule o2_split_body_progress >> simp[] >>
  qexists_tac `oracle` >> gvs[]
QED

Resume o2_split_aligned_step[primitive]:
  irule o2_cut_result_rel_continue >>
  qexists_tac `\u v. o2_body_step_agree f s t u v /\ ~is_terminator i.inst_opcode` >>
  reverse conj_tac
  >- (irule o2_plain_oracle_step >> simp[] >> metis_tac[supply_operand_in_fn]) >>
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  `o2_split_body f bb m n (u with vs_inst_idx := SUC s.vs_inst_idx)
                          (v with vs_inst_idx := SUC t.vs_inst_idx)` suffices_by gvs[] >>
  irule o2_split_body_progress >> simp[] >>
  qexists_tac `oracle` >> gvs[]
QED

Finalise o2_split_aligned_step

Theorem o2_cut_lookup[local]:
  wf_function f /\ o2_split_cut f m e n s t ==>
  ?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb
Proof
  strip_tac >>
  `MEM s.vs_current_bb (fn_labels f)` by
    (Cases_on `s.vs_prev_bb` >> fs[o2_split_cut_def]
     >- metis_tac[supply_entry_label_member] >>
     fs[wf_function_def, fn_succs_closed_def, fn_cfg_edge_def] >> metis_tac[]) >>
  fs[wf_function_def, fn_labels_def, MEM_MAP] >> metis_tac[MEM_lookup_block]
QED

Theorem o2_split_exec_pair[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ MEM bb f.fn_blocks /\
  o2_split_body f bb m n s t /\
  (terminates (o2_oracle_exec oracle bb s) \/
   terminates (o2_oracle_exec oracle (o2_split_image e bb) t)) ==>
  o2_cut_result_rel (o2_split_exit oracle f g m e n)
    (o2_oracle_exec oracle bb s) (o2_oracle_exec oracle (o2_split_image e bb) t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> irule o2_oracle_exec_zip >> simp[] >>
  reverse conj_tac >- simp[o2_split_image_def] >>
  qexists_tac `o2_split_body f bb m n` >> simp[] >> reverse conj_tac
  >- simp[o2_split_body_def] >>
  rpt gen_tac >> strip_tac >> drule_all o2_split_aligned_step >>
  disch_then (qspec_then `oracle` MATCH_ACCEPT_TAC)
QED

Theorem o2_split_iter_pair[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ o2_split_cut f m e n s t /\
  (terminates (o2_oracle_iter oracle f s) \/ terminates (o2_oracle_iter oracle g t)) ==>
  o2_cut_result_rel (o2_split_exit oracle f g m e n)
    (o2_oracle_iter oracle f s) (o2_oracle_iter oracle g t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> drule_then strip_assume_tac o2_edge_wf >>
  drule_all_then strip_assume_tac o2_cut_lookup >>
  `lookup_block t.vs_current_bb g.fn_blocks = SOME (o2_split_image e bb)` by
    (`s.vs_current_bb = t.vs_current_bb` by fs[o2_split_cut_def] >>
     metis_tac[o2_split_image_lookup]) >>
  drule_all o2_split_cut_phis >> simp[] >> strip_tac >>
  `?u v. eval_phis s bb.bb_instructions = OK u /\
         eval_phis t (o2_split_image e bb).bb_instructions = OK v /\
         supply_state_agree f u (v with vs_labels := m) /\
         u.vs_labels = m /\ v.vs_labels = n /\
         u.vs_current_bb = s.vs_current_bb /\ v.vs_current_bb = t.vs_current_bb /\
         u.vs_prev_bb = s.vs_prev_bb /\ v.vs_prev_bb = t.vs_prev_bb /\
         ~u.vs_halted /\ ~v.vs_halted` by
    (first_x_assum irule >> qpat_x_assum `terminates _ \/ terminates _` mp_tac >>
     simp[o2_oracle_iter_def, o2_oracle_block_def] >>
     qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
     qspecl_then [`t`, `(o2_split_image e bb).bb_instructions`] strip_assume_tac
       eval_phis_ok_or_error_defs >> simp[terminates_def]) >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_label, lookup_block_MEM] >>
  `supply_entry_defined f s` by fs[o2_split_cut_def] >>
  `supply_prefix_defined f (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    metis_tac[supply_prefix_defined_eval_phis] >>
  `o2_split_body f bb m n (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)
                         (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (`s.vs_current_bb = t.vs_current_bb` by fs[o2_split_cut_def] >>
     `supply_state_agree f (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)
        ((v with vs_labels := m) with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
       simp[supply_state_agree_inst_idx] >>
     fs[o2_split_body_def]) >>
  fs[o2_oracle_iter_def, o2_oracle_block_def] >>
  irule o2_iter_exit_pair >>
  `o2_cut_result_rel (o2_split_exit oracle f g m e n)
     (o2_oracle_exec oracle bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions))
     (o2_oracle_exec oracle (o2_split_image e bb)
        (v with vs_inst_idx := phi_prefix_length bb.bb_instructions))` by
    (irule o2_split_exec_pair >> simp[] >> qexistsl_tac [`P`, `sr`, `tr`] >> simp[]) >>
  pop_assum (irule o MATCH_MP o2_cut_result_rel_mono) >> simp[o2_split_exit_def]
QED

Theorem o2_chunk_from_image[local]:
  o2_cut_result_rel (o2_split_exit oracle f g m e n) a (o2_oracle_iter oracle g t) ==>
  ?k r. k <= 2 /\ o2_cut_chunk oracle g (fn_labels f) k t r /\
        o2_cut_result_rel (o2_split_cut f m e n) a r
Proof
  disch_tac >> drule o2_cut_result_rel_terminates >> strip_tac >>
  Cases_on `o2_oracle_iter oracle g t`
  >- (fs[o2_split_exit_def] >> Cases_on `MEM v.vs_current_bb (fn_labels f)` >> gvs[]
      >- (qexistsl_tac [`1`, `OK v`] >> simp[o2_cut_chunk_one, terminates_def]) >>
      qexistsl_tac [`SUC 1`, `OK w`] >>
      simp[Once o2_cut_chunk_def, o2_cut_chunk_one, terminates_def]) >>
  qexists_tac `1` >> simp[o2_cut_chunk_one, terminates_def] >>
  Cases_on `a` >> fs[o2_cut_result_rel_def, frame_result_rel_def, result_with_labels_def]
QED

Theorem o2_cfg_split_chunk:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n ==>
  o2_chunk_sim 2 (o2_split_cut f m e n) f g
Proof
  strip_tac >> pure_rewrite_tac[o2_chunk_sim_def] >>
  map_every qx_gen_tac [`oracle`, `s`, `t`] >> strip_tac >>
  conj_tac
  >- (strip_tac >> irule o2_chunk_from_image >>
      irule o2_split_iter_pair >> simp[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `terminates (o2_oracle_iter oracle g t)` by
    (Cases_on `n'` >> fs[o2_cut_chunk_def] >>
     Cases_on `o2_oracle_iter oracle g t` >> fs[terminates_def]) >>
  `o2_cut_result_rel (o2_split_exit oracle f g m e n)
     (o2_oracle_iter oracle f s) (o2_oracle_iter oracle g t)` by
    (irule o2_split_iter_pair >> simp[] >> metis_tac[]) >>
  drule_then strip_assume_tac o2_chunk_from_image >>
  metis_tac[o2_cut_chunk_deterministic]
QED

(* Cursors, unlike successful block iterations, need only the PHI prefix
   to have executed. *)
Theorem o2_edge_target_wf[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n ==> wf_function g
Proof
  simp[o2_cfg_split_edge_def, o2_cfg_split_shape_def, supply_norm_inv_def]
QED

Theorem o2_active_lookup[local]:
  wf_function f /\ active_inst f i s ==>
  ?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
       get_instruction bb s.vs_inst_idx = SOME i
Proof
  rw[wf_function_def, fn_labels_def, active_inst_def] >>
  drule_all_then assume_tac MEM_lookup_block >>
  qexists_tac `bb` >> simp[get_instruction_def]
QED

Theorem o2_lookup_active[local]:
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i ==> active_inst f i s
Proof
  rw[active_inst_def, get_instruction_def, AllCaseEqs()] >>
  metis_tac[lookup_block_label, lookup_block_MEM]
QED

Theorem o2_split_body_cursor[local]:
  o2_split_body f bb m n s t /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction (o2_split_image e bb) t.vs_inst_idx = SOME j ==>
  ?i. get_instruction bb s.vs_inst_idx = SOME i /\ active_inst f i s
Proof
  strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    fs[o2_split_body_def, get_instruction_def, AllCaseEqs(), o2_split_image_def] >>
  qexists_tac `EL s.vs_inst_idx bb.bb_instructions` >>
  simp[get_instruction_def] >> metis_tac[o2_lookup_active, get_instruction_def]
QED

Theorem o2_split_body_lookup[local]:
  o2_cfg_split_shape (sr,f) e (tr,g) /\ o2_split_body f bb m n s t /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb ==>
  lookup_block t.vs_current_bb g.fn_blocks = SOME (o2_split_image e bb)
Proof
  fs[o2_split_body_def] >> metis_tac[o2_split_image_lookup]
QED

Theorem o2_split_enters[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ o2_split_cut f m e n u v /\
  enters_block g v t /\ active_inst g j t ==>
  ?bb i s. enters_block f u s /\ active_inst f i s /\
           lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
           o2_split_body f bb m n s t
Proof
  strip_tac >> drule_then strip_assume_tac o2_edge_wf >>
  drule_then assume_tac o2_edge_target_wf >>
  drule_all_then strip_assume_tac o2_cut_lookup >>
  `u.vs_current_bb = v.vs_current_bb /\ supply_entry_defined f u` by fs[o2_split_cut_def] >>
  `lookup_block v.vs_current_bb g.fn_blocks = SOME (o2_split_image e bb)` by
    metis_tac[o2_split_image_lookup] >>
  drule_all_then strip_assume_tac (SIMP_RULE bool_ss [LET_THM] o2_split_cut_phis) >>
  gvs[enters_block_def] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = u.vs_current_bb` by
    metis_tac[lookup_block_label, lookup_block_MEM] >>
  qmatch_goalsub_abbrev_tac `active_inst f _ s` >>
  qmatch_goalsub_abbrev_tac `o2_split_body f bb _ _ s t` >>
  `o2_split_body f bb u'.vs_labels s_phi.vs_labels s t` by
    (simp[Abbr `s`, Abbr `t`, o2_split_body_def, supply_state_agree_inst_idx] >>
     metis_tac[supply_prefix_defined_eval_phis]) >>
  `t.vs_current_bb = v.vs_current_bb /\ s.vs_current_bb = v.vs_current_bb` by
    simp[Abbr `s`, Abbr `t`] >>
  drule_all_then strip_assume_tac o2_active_lookup >>
  `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` by simp[] >>
  `get_instruction (o2_split_image e bb) t.vs_inst_idx = SOME j` by metis_tac[SOME_11] >>
  drule_all_then strip_assume_tac o2_split_body_cursor >> metis_tac[]
QED

Definition o2_split_prefix_paired_def[local]:
  o2_split_prefix_paired oracle f s0 m e n j t <=>
    ?bb i s. o2_frame_prefix oracle f s0 i s /\
      lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
      o2_split_body f bb m n s t /\
      get_instruction (o2_split_image e bb) t.vs_inst_idx = SOME j
End

(* During forwarding, the source is still observed at its terminator. The
   residual starts at the current target index, not at block entry. *)
Definition o2_split_prefix_pending_def[local]:
  o2_split_prefix_pending oracle f s0 m e n j t <=>
    ?i s u w. o2_frame_prefix oracle f s0 i s /\
      is_terminator i.inst_opcode /\ o2_oracle_step oracle i s = OK u /\
      ~u.vs_halted /\ t.vs_current_bb = e.ocs_forward.bb_label /\
      get_instruction e.ocs_forward t.vs_inst_idx = SOME j /\
      o2_oracle_exec oracle e.ocs_forward t = OK w /\ o2_split_cut f m e n u w
End

Theorem o2_split_paired_at_active[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  o2_frame_prefix oracle f s0 i s /\ lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  o2_split_body f bb m n s t /\ active_inst g j t ==>
  o2_split_prefix_paired oracle f s0 m e n j t
Proof
  strip_tac >> drule_then strip_assume_tac o2_edge_wf >>
  drule_then assume_tac o2_edge_target_wf >>
  drule_all_then assume_tac o2_split_body_lookup >>
  drule_all_then strip_assume_tac o2_active_lookup >>
  gvs[o2_split_prefix_paired_def] >> metis_tac[]
QED

Theorem o2_split_paired_start[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ o2_split_cut f m e n s0 t0 /\
  enters_block g t0 t /\ active_inst g j t ==>
  o2_split_prefix_paired oracle f s0 m e n j t
Proof
  strip_tac >> drule_all_then strip_assume_tac o2_split_enters >>
  drule_all_then assume_tac o2_frame_prefix_start >>
  irule o2_split_paired_at_active >> metis_tac[]
QED

Theorem o2_split_paired_enter[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ o2_split_cut f m e n u v /\
  o2_frame_prefix oracle f s0 i s /\ is_terminator i.inst_opcode /\
  o2_oracle_step oracle i s = OK u /\ ~u.vs_halted /\
  enters_block g v t /\ active_inst g j t ==>
  o2_split_prefix_paired oracle f s0 m e n j t
Proof
  strip_tac >> drule_all_then strip_assume_tac o2_split_enters >>
  irule o2_split_paired_at_active >> simp[] >>
  metis_tac[o2_frame_prefix_block]
QED

Theorem o2_split_aligned_ok[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  o2_split_prefix_paired oracle f s0 m e n j t /\ o2_oracle_step oracle j t = OK v ==>
  ?bb i s u. o2_frame_prefix oracle f s0 i s /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
    i.inst_opcode = j.inst_opcode /\ o2_oracle_step oracle i s = OK u /\
    (if is_terminator j.inst_opcode then o2_split_exit oracle f g m e n u v
     else o2_split_body f bb m n (u with vs_inst_idx := SUC s.vs_inst_idx)
                                  (v with vs_inst_idx := SUC t.vs_inst_idx))
Proof
  rw[o2_split_prefix_paired_def] >> drule_then strip_assume_tac o2_edge_wf >>
  `get_instruction bb s.vs_inst_idx = SOME i` by
    (drule_then assume_tac o2_frame_prefix_active >>
     drule_all_then strip_assume_tac o2_active_lookup >> gvs[]) >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule_all o2_split_aligned_step >> disch_then (qspec_then `oracle` mp_tac) >>
  simp[terminates_def] >> strip_tac >>
  Cases_on `is_terminator j.inst_opcode` >> fs[] >> metis_tac[]
QED

Theorem o2_split_paired_next[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  o2_split_prefix_paired oracle f s0 m e n j t /\
  ~is_terminator j.inst_opcode /\ o2_oracle_step oracle j t = OK v /\
  active_inst g j' (v with vs_inst_idx := SUC t.vs_inst_idx) ==>
  o2_split_prefix_paired oracle f s0 m e n j' (v with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> drule_all_then strip_assume_tac o2_split_aligned_ok >>
  qpat_x_assum `if _ then _ else _` mp_tac >> simp[] >> strip_tac >>
  rename1 `o2_oracle_step oracle i s = OK u` >>
  qmatch_asmsub_abbrev_tac `o2_split_body _ _ _ _ s' t'` >>
  `s'.vs_current_bb = s.vs_current_bb` by
    (simp[Abbr `s'`] >> metis_tac[o2_oracle_nonterm_keeps_bb]) >>
  `lookup_block s'.vs_current_bb f.fn_blocks = SOME bb` by simp[] >>
  `lookup_block t'.vs_current_bb g.fn_blocks = SOME (o2_split_image e bb)` by
    (irule o2_split_body_lookup >> metis_tac[o2_edge_wf]) >>
  `wf_function g` by metis_tac[o2_edge_target_wf] >>
  drule_all_then strip_assume_tac o2_active_lookup >>
  `get_instruction (o2_split_image e bb) t'.vs_inst_idx = SOME j'` by metis_tac[SOME_11] >>
  drule_all_then strip_assume_tac o2_split_body_cursor >>
  rename1 `active_inst f i' s'` >>
  `o2_frame_prefix oracle f s0 i' s'` by
    (qpat_x_assum `active_inst f i' s'` mp_tac >> simp[Abbr `s'`] >>
     metis_tac[o2_frame_prefix_next]) >>
  simp[o2_split_prefix_paired_def] >> metis_tac[]
QED

Theorem o2_split_target_labels[local]:
  o2_cfg_split_shape (sr,f) e (tr,g) ==>
  fn_labels g = fn_labels f ++ [e.ocs_forward.bb_label]
Proof
  simp[o2_cfg_split_shape_def] >> strip_tac >>
  qpat_x_assum `insert_split_supply _ _ _ _ = _` mp_tac >>
  simp[cfgNormDefsTheory.insert_split_supply_def] >> disch_then (SUBST1_TAC o SYM) >>
  simp[fn_labels_def] >>
  Cases_on `e.ocs_pred.bb_label = e.ocs_target.bb_label` >>
  simp[cfgNormDefsTheory.update_phis_for_split_def,
       cfgNormSimTheory.subst_label_terminator_bb_label]
QED

Theorem o2_split_offcut_label[local]:
  o2_cfg_split_shape (sr,f) e (tr,g) /\ enters_block g v t /\
  ~MEM v.vs_current_bb (fn_labels f) ==>
  v.vs_current_bb = e.ocs_forward.bb_label
Proof
  strip_tac >> drule_then assume_tac o2_split_target_labels >>
  fs[enters_block_def] >>
  `MEM v.vs_current_bb (fn_labels g)` by
    (pure_rewrite_tac[fn_labels_def, MEM_MAP] >> qexists_tac `bb` >>
     metis_tac[lookup_block_label, lookup_block_MEM]) >>
  qpat_x_assum `MEM _ (fn_labels g)` mp_tac >> simp[]
QED

Theorem o2_iter_entered[local]:
  lookup_block v.vs_current_bb g.fn_blocks = SOME bb /\ enters_block g v t ==>
  t.vs_current_bb = v.vs_current_bb /\
  o2_oracle_iter oracle g v = o2_iter_exit (o2_oracle_exec oracle bb t)
Proof
  rw[enters_block_def] >> gvs[o2_oracle_iter_def, o2_oracle_block_def] >>
  drule_then ACCEPT_TAC eval_phis_preserves_current_bb
QED

Theorem o2_iter_exit_OK[local]:
  o2_iter_exit r = OK w ==> r = OK w
Proof
  Cases_on `r` >> simp[o2_iter_exit_def] >> rw[]
QED

Theorem o2_split_pending_enter[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  o2_frame_prefix oracle f s0 i s /\ is_terminator i.inst_opcode /\
  o2_oracle_step oracle i s = OK u /\ ~u.vs_halted /\
  ~MEM v.vs_current_bb (fn_labels f) /\ o2_oracle_iter oracle g v = OK w /\
  o2_split_cut f m e n u w /\ enters_block g v t /\ active_inst g j t ==>
  o2_split_prefix_pending oracle f s0 m e n j t
Proof
  strip_tac >> drule_then strip_assume_tac o2_edge_wf >>
  drule_all_then assume_tac o2_split_offcut_label >>
  `lookup_block v.vs_current_bb g.fn_blocks = SOME e.ocs_forward` by
    metis_tac[o2_split_forward_lookup] >>
  drule_all o2_iter_entered >> disch_then (qspec_then `oracle` strip_assume_tac) >>
  `o2_oracle_exec oracle e.ocs_forward t = OK w` by metis_tac[o2_iter_exit_OK] >>
  `wf_function g` by metis_tac[o2_edge_target_wf] >>
  drule_all_then strip_assume_tac o2_active_lookup >>
  gvs[o2_split_prefix_pending_def] >> metis_tac[]
QED

Theorem o2_split_paired_block[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  o2_split_prefix_paired oracle f s0 m e n j t /\
  is_terminator j.inst_opcode /\ o2_oracle_step oracle j t = OK v /\
  enters_block g v t' /\ active_inst g j' t' ==>
  o2_split_prefix_paired oracle f s0 m e n j' t' \/
  o2_split_prefix_pending oracle f s0 m e n j' t'
Proof
  strip_tac >> drule_all_then strip_assume_tac o2_split_aligned_ok >>
  qpat_x_assum `if _ then _ else _` mp_tac >> simp[o2_split_exit_def] >> strip_tac
  >- (disj1_tac >> irule o2_split_paired_enter >> metis_tac[]) >>
  disj2_tac >> irule o2_split_pending_enter >> metis_tac[]
QED

Theorem o2_split_pending_next[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  o2_split_prefix_pending oracle f s0 m e n j t /\
  ~is_terminator j.inst_opcode /\ o2_oracle_step oracle j t = OK v /\
  active_inst g j' (v with vs_inst_idx := SUC t.vs_inst_idx) ==>
  o2_split_prefix_pending oracle f s0 m e n j' (v with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  rw[o2_split_prefix_pending_def] >>
  qpat_x_assum `o2_oracle_exec _ _ _ = OK w` mp_tac >>
  simp[Once o2_oracle_exec_def] >> strip_tac >>
  `v.vs_current_bb = e.ocs_forward.bb_label` by
    metis_tac[o2_oracle_nonterm_keeps_bb] >>
  `lookup_block v.vs_current_bb g.fn_blocks = SOME e.ocs_forward` by
    metis_tac[o2_edge_wf, o2_split_forward_lookup] >>
  `wf_function g` by metis_tac[o2_edge_target_wf] >>
  drule_all_then strip_assume_tac o2_active_lookup >> gvs[] >>
  metis_tac[]
QED

Theorem o2_split_pending_block[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  o2_split_prefix_pending oracle f s0 m e n j t /\
  is_terminator j.inst_opcode /\ o2_oracle_step oracle j t = OK v /\ ~v.vs_halted /\
  enters_block g v t' /\ active_inst g j' t' ==>
  o2_split_prefix_paired oracle f s0 m e n j' t'
Proof
  rw[o2_split_prefix_pending_def] >>
  qpat_x_assum `o2_oracle_exec _ _ _ = OK w` mp_tac >>
  simp[Once o2_oracle_exec_def] >> strip_tac >>
  irule o2_split_paired_enter >> metis_tac[]
QED

Theorem o2_split_prefix_phases[local]:
  !oracle g t0 j t. o2_frame_prefix oracle g t0 j t ==>
  !P sr f m e tr n s0.
    o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ o2_split_cut f m e n s0 t0 ==>
    o2_split_prefix_paired oracle f s0 m e n j t \/
    o2_split_prefix_pending oracle f s0 m e n j t
Proof
  ho_match_mp_tac o2_frame_prefix_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (disj1_tac >> irule o2_split_paired_start >> metis_tac[]) >>
  first_x_assum (drule_all_then strip_assume_tac)
  >- (disj1_tac >> irule o2_split_paired_next >> metis_tac[])
  >- (disj2_tac >> irule o2_split_pending_next >> metis_tac[])
  >- (irule o2_split_paired_block >> metis_tac[]) >>
  disj1_tac >> irule o2_split_pending_block >> metis_tac[]
QED

Theorem o2_split_body_operand_agree[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  o2_split_body f bb m n s t /\ get_instruction bb s.vs_inst_idx = SOME i ==>
  !op. MEM op (inst_value_operands i) ==> eval_operand op s = eval_operand op t
Proof
  strip_tac >> drule_then strip_assume_tac o2_edge_wf >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed bb` by fs[wf_function_def] >>
  fs[o2_split_body_def, get_instruction_def, AllCaseEqs()] >>
  `i.inst_opcode <> PHI /\ MEM i bb.bb_instructions` by
    metis_tac[EL_MEM, supply_body_non_phi] >>
  drule_all_then strip_assume_tac o2_edge_value_operands >>
  metis_tac[value_operands_subset]
QED

Theorem o2_split_frame_prefix_project:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  o2_split_cut f m e n s0 t0 /\ o2_frame_prefix oracle g t0 j t ==>
    (?bb i s. o2_frame_prefix oracle f s0 i s /\
      lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
      lookup_block t.vs_current_bb g.fn_blocks = SOME (o2_split_image e bb) /\
      s.vs_inst_idx = t.vs_inst_idx /\
      get_instruction bb s.vs_inst_idx = SOME i /\
      get_instruction (o2_split_image e bb) t.vs_inst_idx = SOME j /\
      supply_state_agree f s (t with vs_labels := s.vs_labels) /\
      (!op. MEM op (inst_value_operands i) ==> eval_operand op s = eval_operand op t)) \/
    MEM j e.ocs_forward.bb_instructions
Proof
  strip_tac >> drule_all_then strip_assume_tac o2_split_prefix_phases
  >- (disj1_tac >> fs[o2_split_prefix_paired_def] >>
      drule_then strip_assume_tac o2_edge_wf >>
      `get_instruction bb s.vs_inst_idx = SOME i` by
        (qpat_assum `o2_frame_prefix _ f _ _ _`
           (assume_tac o MATCH_MP o2_frame_prefix_active) >>
         drule_all_then strip_assume_tac o2_active_lookup >> gvs[]) >>
      drule_all_then assume_tac o2_split_body_lookup >>
      qexistsl_tac [`bb`, `i`, `s`] >> simp[] >>
      conj_tac >- fs[o2_split_body_def] >>
      conj_tac >- fs[o2_split_body_def] >>
      rpt strip_tac >> irule o2_split_body_operand_agree >> metis_tac[]) >>
  fs[o2_split_prefix_pending_def, get_instruction_def, AllCaseEqs()] >>
  metis_tac[EL_MEM]
QED
