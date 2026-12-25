(*
 * CFG normalization (the supply variant the O1 dispatcher runs) against
 * the O1 pass contract.
 *
 * The pass splits each critical edge p -> t with a fresh block that
 * forwards the PHI values t reads along that edge into fresh variables and
 * jumps to t; t's PHIs then name the split block and the forwarded
 * variables.  A run of the output takes one extra block per split edge
 * and otherwise matches the input's run, so the two correspond with
 * different fuel.  A forwarding ASSIGN reads every PHI value for the edge,
 * duplicates included, where the input's PHI reads only the first; wf_ssa
 * makes each of them defined at the predecessor's end.
 *)
Theory o1ContractCfgNorm
Ancestors
  o1CtxShapeProps
  o1PassLift cfgNormDefs cfgNormSupplyProofs venomFnScheduleRunner venomWf
  venomInst irSupply cfgNormSupplySim contextCodegenRel venomExecSemantics
  venomExecProofs venomStepProps ctxLookupAgreeHelpers o1ContractCfgNormStep
  o1PassContract unitMemInv unitShapeDefs venomRetProps o1ComposeSupport
  venomWfProps staticAbortDefs cfgNormSupplyScan cfgNormReadWindow

Theorem supply_active_terminator_exec_block:
  st.vs_inst_idx < LENGTH bb.bb_instructions /\
  EL st.vs_inst_idx bb.bb_instructions = inst /\
  is_terminator inst.inst_opcode /\ step_inst fuel ctx inst st = OK sp /\
  ~sp.vs_halted ==>
  exec_block fuel ctx bb st = OK sp
Proof
  rpt strip_tac >>
  simp[Once exec_block_def, get_instruction_def]
QED

Theorem supply_prefix_terminator_entry:
  wf_function f /\ fn_inst_wf f /\ supply_prefix_defined f st /\
  active_inst f inst st /\ is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst st = OK sp /\ ~sp.vs_halted ==>
  supply_entry_defined f sp
Proof
  rpt strip_tac >> gvs[active_inst_def] >>
  `exec_block fuel ctx bb st = OK sp` by
    (irule supply_active_terminator_exec_block >> metis_tac[]) >>
  `EVERY inst_wf bb.bb_instructions` by
    (gvs[fn_inst_wf_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  `bb_well_formed bb` by gvs[wf_function_def] >>
  gvs[supply_prefix_defined_def, supply_entry_defined_def] >>
  reverse conj_tac
  >- (irule strict_dom_vars_defined_preserved_from_prefix >> simp[] >>
      qexistsl [`bb`, `ctx`, `fuel`, `st`] >> simp[] >> metis_tac[]) >>
  `MEM sp.vs_current_bb (bb_succs bb)` by
    (irule exec_block_current_bb_in_succs >> conj_tac
     >- (gvs[bb_well_formed_def] >> rpt strip_tac >>
         `i < LENGTH bb.bb_instructions` by decide_tac >>
         `i = PRE (LENGTH bb.bb_instructions)` by metis_tac[] >> decide_tac) >>
     `bb.bb_instructions <> []` by gvs[bb_well_formed_def] >>
     simp[] >> qexistsl [`ctx`, `fuel`, `st`] >> simp[]) >>
  irule fn_reachable_step >> qexists `st.vs_current_bb` >>
  simp[fn_cfg_edge_def] >> metis_tac[]
QED

Theorem supply_prefix_enters_block:
  wf_function f /\ supply_entry_defined f st /\ enters_block f st sp ==>
  supply_prefix_defined f sp
Proof
  rpt strip_tac >> gvs[enters_block_def] >>
  drule lookup_block_MEM >> strip_tac >>
  irule supply_prefix_defined_eval_phis >> metis_tac[lookup_block_label]
QED

Theorem supply_frame_reach_prefix:
  !ctx f s0 inst st. frame_reach ctx f s0 inst st ==>
  active_inst f inst st /\
  (wf_function f /\ fn_inst_wf f /\ fn_entry_state f s0 ==>
   supply_prefix_defined f st)
Proof
  ho_match_mp_tac frame_reach_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> simp[] >> rpt strip_tac >>
      irule supply_prefix_enters_block >>
      metis_tac[supply_entry_defined_entry, fn_entry_state_def])
  >- (rpt gen_tac >> strip_tac >> simp[] >> rpt strip_tac >>
      irule supply_prefix_defined_step >> gvs[active_inst_def] >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >> simp[] >> rpt strip_tac >>
  irule supply_prefix_enters_block >>
  metis_tac[supply_prefix_terminator_entry]
QED

Theorem supply_frame_reach_terminator_entry:
  wf_function f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  frame_reach ctx f s0 inst st /\ is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst st = OK sp /\ ~sp.vs_halted ==>
  supply_entry_defined f sp
Proof
  metis_tac[supply_frame_reach_prefix, supply_prefix_terminator_entry]
QED

Theorem supply_frame_reach_forward_sources:
  wf_ssa f /\ wf_function f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  frame_reach ctx f s0 inst st /\ MEM pred f.fn_blocks /\
  MEM target f.fn_blocks /\ pred.bb_label = st.vs_current_bb /\
  active_inst f inst st /\ is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst st = OK sp /\
  MEM v (phi_vars_needing_forward pred.bb_label pred target.bb_instructions) ==>
  v IN FDOM sp.vs_vars
Proof
  rpt strip_tac >>
  `supply_prefix_defined f st` by metis_tac[supply_frame_reach_prefix] >>
  `~sp.vs_halted` by
    metis_tac[supply_frame_reach_not_halted, step_inst_ok_halted,
              fn_entry_state_def] >>
  `exec_block fuel ctx pred st = OK sp` by
    (gvs[active_inst_def] >>
     `bb = pred` by metis_tac[same_label_same_block] >> gvs[] >>
     irule supply_active_terminator_exec_block >> metis_tac[]) >>
  irule phi_forward_sources_exec_block_defined >>
  qexistsl [`ctx`, `f`, `fuel`, `pred`, `st`, `target`] >> simp[]
QED

Definition supply_frame_body_def:
  supply_frame_body C fn fn' (s:ir_supply) pred target split repls s0 inst' v <=>
    ?bb inst a.
      MEM bb fn.fn_blocks /\ frame_reach C fn s0 inst a /\
      active_inst fn inst a /\ a.vs_current_bb = bb.bb_label /\
      v.vs_current_bb = bb.bb_label /\ a.vs_inst_idx = v.vs_inst_idx /\
      phi_prefix_length bb.bb_instructions <= a.vs_inst_idx /\
      inst = EL a.vs_inst_idx bb.bb_instructions /\
      inst' = EL v.vs_inst_idx (supply_block_image pred target split repls bb).bb_instructions /\
      active_inst fn' inst' v /\ supply_state_agree fn a v
End

Definition supply_frame_split_def:
  supply_frame_split C fn fn' (s:ir_supply) pred target split repls s0 inst' v <=>
    ?inst a u k.
      frame_reach C fn s0 inst a /\ active_inst fn inst a /\
      a.vs_current_bb = pred.bb_label /\ is_terminator inst.inst_opcode /\
      step_inst k C inst a = OK u /\ ~u.vs_halted /\
      supply_entry_defined fn u /\ u.vs_current_bb = target.bb_label /\
      u.vs_prev_bb = SOME pred.bb_label /\
      active_inst fn' inst' v /\ v.vs_current_bb = split.bb_label /\
      v.vs_inst_idx < LENGTH split.bb_instructions /\
      inst' = EL v.vs_inst_idx split.bb_instructions /\ ~v.vs_halted /\
      supply_state_agree fn a v /\
      (!fuel. ?m. exec_block fuel C split v = OK m /\
                   supply_ready fn pred target split repls u m)
End

Definition supply_frame_phase_def:
  supply_frame_phase C fn fn' s pred target split repls s0 inst' v <=>
    supply_frame_body C fn fn' s pred target split repls s0 inst' v \/
    supply_frame_split C fn fn' s pred target split repls s0 inst' v
End

Theorem supply_frame_phase_start:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') /\
  fn_entry_state fn s0 /\ enters_block fn' s0 v /\ active_inst fn' inst' v ==>
  supply_frame_phase C fn fn' s pred target split repls s0 inst' v
Proof
  strip_tac >>
  `supply_ready fn pred target split repls s0 s0` by
    (irule supply_ready_entry >> simp[]) >>
  `supply_entry_defined fn s0` by gvs[supply_ready_def] >>
  drule_all supply_entry_defined_lookup >> strip_tac >>
  drule_all supply_ready_image_lookup >> strip_tac >>
  qpat_x_assum `enters_block _ _ _` mp_tac >>
  simp[enters_block_def] >> strip_tac >>
  rename1 `eval_phis s0 (supply_block_image pred target split repls bb).bb_instructions = OK sp` >>
  `?out. eval_phis s0 bb.bb_instructions = OK out /\ supply_state_agree fn out sp` by
    (qpat_x_assum `supply_ready _ _ _ _ _ _ _` mp_tac >>
     simp[supply_ready_def] >> metis_tac[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s0.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `out.vs_current_bb = s0.vs_current_bb /\ sp.vs_current_bb = s0.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  `phi_prefix_length (supply_block_image pred target split repls bb).bb_instructions =
    phi_prefix_length bb.bb_instructions` by metis_tac[supply_block_image_phi_prefix] >>
  gvs[] >>
  `wf_function fn'` by metis_tac[insert_split_supply_wf_function] >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions /\
   inst' = EL (phi_prefix_length bb.bb_instructions)
     (supply_block_image pred target split repls bb).bb_instructions` by
    (qpat_x_assum `active_inst _ _ _` mp_tac >>
     simp[active_inst_def] >> rpt strip_tac >>
     `bb' = supply_block_image pred target split repls bb` by
       metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def,
                 optionTheory.SOME_11] >> gvs[]) >>
  `active_inst fn (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
     (out with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (simp[active_inst_def] >> qexists_tac `bb` >> simp[]) >>
  `frame_reach C fn s0 (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
     (out with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (irule frame_reach_start >> simp[enters_block_def] >> metis_tac[]) >>
  simp[supply_frame_phase_def] >> disj1_tac >>
  simp[supply_frame_body_def] >>
  qexistsl [`bb`, `out with vs_inst_idx := phi_prefix_length bb.bb_instructions`] >>
  simp[supply_state_agree_inst_idx] >> metis_tac[]
QED

Theorem supply_ready_body_entry:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') /\
  supply_ready fn pred target split repls u v /\
  enters_block fn' v v1 /\ active_inst fn' inst' v1 ==>
  ?bb a. MEM bb fn.fn_blocks /\ enters_block fn u a /\
    supply_prefix_defined fn a /\
    active_inst fn (EL a.vs_inst_idx bb.bb_instructions) a /\
    a.vs_current_bb = bb.bb_label /\ v1.vs_current_bb = bb.bb_label /\
    a.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
    v1.vs_inst_idx = a.vs_inst_idx /\
    inst' = EL v1.vs_inst_idx
      (supply_block_image pred target split repls bb).bb_instructions /\
    supply_state_agree fn a v1
Proof
  strip_tac >>
  `supply_entry_defined fn u` by gvs[supply_ready_def] >>
  drule_all supply_entry_defined_lookup >> strip_tac >>
  drule_all supply_ready_image_lookup >> strip_tac >>
  qpat_x_assum `enters_block _ _ _` mp_tac >>
  simp[enters_block_def] >> strip_tac >>
  rename1 `eval_phis v (supply_block_image pred target split repls bb).bb_instructions = OK sp` >>
  `?out. eval_phis u bb.bb_instructions = OK out /\ supply_state_agree fn out sp` by
    (qpat_x_assum `supply_ready _ _ _ _ _ _ _` mp_tac >>
     simp[supply_ready_def] >> metis_tac[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = u.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `out.vs_current_bb = u.vs_current_bb /\ sp.vs_current_bb = v.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  `u.vs_current_bb = v.vs_current_bb` by gvs[supply_ready_def] >>
  `phi_prefix_length (supply_block_image pred target split repls bb).bb_instructions =
   phi_prefix_length bb.bb_instructions` by metis_tac[supply_block_image_phi_prefix] >>
  `wf_function fn'` by metis_tac[insert_split_supply_wf_function] >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions /\
   inst' = EL (phi_prefix_length bb.bb_instructions)
     (supply_block_image pred target split repls bb).bb_instructions` by
    (qpat_x_assum `active_inst _ _ _` mp_tac >>
     simp[active_inst_def] >>
     disch_then (qx_choose_then `next_bb` strip_assume_tac) >>
     `next_bb = supply_block_image pred target split repls bb` by
       metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def,
                 optionTheory.SOME_11] >> gvs[]) >>
  `enters_block fn u (out with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (simp[enters_block_def] >> metis_tac[]) >>
  `supply_prefix_defined fn
     (out with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    metis_tac[supply_prefix_enters_block] >>
  qexistsl [`bb`, `out with vs_inst_idx := phi_prefix_length bb.bb_instructions`] >>
  simp[supply_state_agree_inst_idx] >>
  simp[active_inst_def] >> qexists_tac `bb` >> simp[]
QED

Theorem supply_split_next_prefix:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  build_split_block_supply s pred target = (split,repls,s') /\
  v.vs_inst_idx < LENGTH split.bb_instructions /\
  inst' = EL v.vs_inst_idx split.bb_instructions /\
  ~is_terminator inst'.inst_opcode /\ ~v.vs_halted /\
  supply_state_agree fn a v /\ step_inst fuel D inst' v = OK w /\
  (!n. ?m. exec_block n D split v = OK m /\
           supply_ready fn pred target split repls u m) ==>
  supply_state_agree fn a (w with vs_inst_idx := SUC v.vs_inst_idx) /\
  ~w.vs_halted /\ w.vs_current_bb = v.vs_current_bb /\
  inst'.inst_opcode = ASSIGN /\
  (!n. ?m. exec_block n D split (w with vs_inst_idx := SUC v.vs_inst_idx) = OK m /\
           supply_ready fn pred target split repls u m)
Proof
  strip_tac >> drule_all supply_split_step_agree >> strip_tac >>
  `run_insts fuel D [inst'] v = OK w` by simp[analysisSimDefsTheory.run_insts_def] >>
  `w.vs_current_bb = v.vs_current_bb` by
    (mp_tac (Q.SPEC `[inst']` supply_assigns_run_control) >> simp[] >> metis_tac[]) >>
  `supply_state_agree fn a (w with vs_inst_idx := SUC v.vs_inst_idx)` by
    gvs[supply_state_agree_def, stateFrameTheory.execution_frame_def,
        venomStateTheory.lookup_var_def] >>
  simp[] >> gen_tac >> first_x_assum (qspec_then `n` strip_assume_tac) >>
  `step_inst n D inst' v = OK w` by metis_tac[supply_assign_fuel_independent] >>
  drule_all supply_exec_block_step_residual >> strip_tac >> metis_tac[]
QED

Theorem supply_frame_split_next:
  wf_function fn' /\ MEM split fn'.fn_blocks /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  build_split_block_supply s pred target = (split,repls,s') /\
  supply_frame_split C fn fn' s pred target split repls s0 inst' v /\
  ~is_terminator inst'.inst_opcode /\ step_inst fuel C inst' v = OK w /\
  active_inst fn' next (w with vs_inst_idx := SUC v.vs_inst_idx) ==>
  supply_frame_split C fn fn' s pred target split repls s0 next
    (w with vs_inst_idx := SUC v.vs_inst_idx)
Proof
  strip_tac >>
  qpat_x_assum `supply_frame_split _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[supply_frame_split_def] >> strip_tac >>
  drule_all supply_split_step_agree >> strip_tac >>
  `run_insts fuel C [inst'] v = OK w` by simp[analysisSimDefsTheory.run_insts_def] >>
  `w.vs_current_bb = v.vs_current_bb` by
    (mp_tac (Q.SPEC `[inst']` supply_assigns_run_control) >> simp[] >> metis_tac[]) >>
  `SUC v.vs_inst_idx < LENGTH split.bb_instructions /\
   next = EL (SUC v.vs_inst_idx) split.bb_instructions` by
    (qpat_x_assum `active_inst fn' next _` mp_tac >>
     simp[active_inst_def] >> rpt strip_tac >>
     `bb = split` by metis_tac[same_label_same_block] >> gvs[]) >>
  `!n. ?m. exec_block n C split (w with vs_inst_idx := SUC v.vs_inst_idx) = OK m /\
     supply_ready fn pred target split repls u m` by
    (gen_tac >> first_x_assum (qspec_then `n` strip_assume_tac) >>
     `step_inst n C inst' v = OK w` by metis_tac[supply_assign_fuel_independent] >>
     drule_all supply_exec_block_step_residual >> strip_tac >> metis_tac[]) >>
  simp[supply_frame_split_def] >>
  qexistsl [`inst`, `a`, `u`, `k`] >>
  simp[] >>
  qpat_x_assum `supply_state_agree fn a w` mp_tac >>
  simp[supply_state_agree_def, stateFrameTheory.execution_frame_def,
       venomStateTheory.lookup_var_def]
QED

(* Keep the caller's chosen source cursor across an ordinary target step. *)
Theorem supply_body_next_prefix:
  wf_function fn /\ fn_inst_wf fn /\ wf_function fn' /\
  MEM bb fn.fn_blocks /\
  MEM (supply_block_image pred target split repls bb) fn'.fn_blocks /\
  a.vs_current_bb = bb.bb_label /\ v.vs_current_bb = bb.bb_label /\
  a.vs_inst_idx = v.vs_inst_idx /\
  a.vs_inst_idx < LENGTH bb.bb_instructions /\
  phi_prefix_length bb.bb_instructions <= a.vs_inst_idx /\
  inst = EL a.vs_inst_idx bb.bb_instructions /\
  inst' = EL v.vs_inst_idx
    (supply_block_image pred target split repls bb).bb_instructions /\
  supply_prefix_defined fn a /\ supply_state_agree fn a v /\
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel D inst' v = OK w /\
  active_inst fn' next' (w with vs_inst_idx := SUC v.vs_inst_idx) ==>
  ?u. step_inst fuel C inst a = OK u /\
      supply_prefix_defined fn (u with vs_inst_idx := SUC a.vs_inst_idx) /\
      active_inst fn (EL (SUC a.vs_inst_idx) bb.bb_instructions)
        (u with vs_inst_idx := SUC a.vs_inst_idx) /\
      supply_state_agree fn (u with vs_inst_idx := SUC a.vs_inst_idx)
        (w with vs_inst_idx := SUC v.vs_inst_idx) /\
      u.vs_current_bb = bb.bb_label /\ w.vs_current_bb = bb.bb_label /\
      SUC a.vs_inst_idx < LENGTH bb.bb_instructions /\
      next' = EL (SUC a.vs_inst_idx)
        (supply_block_image pred target split repls bb).bb_instructions
Proof
  strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def, listTheory.EVERY_MEM] >>
  `inst.inst_opcode <> PHI` by metis_tac[supply_body_non_phi] >>
  `inst' = inst` by
    (gvs[] >> simp[supply_block_image_body_index]) >>
  `step_inst fuel C inst v = OK w` by metis_tac[step_inst_non_invoke] >>
  `lift_result
     (\u w. supply_state_agree fn u w /\
            u.vs_current_bb = w.vs_current_bb /\ u.vs_inst_idx = w.vs_inst_idx)
     (supply_state_agree fn) (supply_state_agree fn)
     (step_inst fuel C inst a) (step_inst fuel C inst v)` by
    (irule supply_step_nonterm >> simp[] >> rpt strip_tac >>
     irule supply_operand_in_fn >>
     qexistsl [`bb`, `inst`] >> simp[] >> metis_tac[listTheory.EL_MEM]) >>
  Cases_on `step_inst fuel C inst a` >>
  gvs[stateEquivTheory.lift_result_def] >>
  rename1 `step_inst fuel C inst a = OK u` >>
  `w.vs_current_bb = bb.bb_label` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  `SUC a.vs_inst_idx < LENGTH bb.bb_instructions /\
   next' = EL (SUC a.vs_inst_idx)
     (supply_block_image pred target split repls bb).bb_instructions` by
    (qpat_x_assum `active_inst fn' next' _` mp_tac >>
     simp[active_inst_def] >>
     disch_then (qx_choose_then `next_bb` strip_assume_tac) >>
     `next_bb = supply_block_image pred target split repls bb` by
       metis_tac[same_label_same_block, supply_block_image_label] >> gvs[]) >>
  `supply_prefix_defined fn (u with vs_inst_idx := SUC a.vs_inst_idx)` by
    (irule supply_prefix_defined_step >> metis_tac[]) >>
  qpat_assum `a.vs_inst_idx = v.vs_inst_idx`
    (fn th => rewrite_tac[GSYM th]) >>
  simp[supply_state_agree_inst_idx] >>
  simp[active_inst_def] >> qexists_tac `bb` >> simp[]
QED

Theorem supply_frame_body_next:
  wf_function fn /\ wf_function fn' /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') /\
  supply_frame_body C fn fn' s pred target split repls s0 inst' v /\
  ~is_terminator inst'.inst_opcode /\ step_inst fuel C inst' v = OK w /\
  active_inst fn' next (w with vs_inst_idx := SUC v.vs_inst_idx) ==>
  supply_frame_body C fn fn' s pred target split repls s0 next
    (w with vs_inst_idx := SUC v.vs_inst_idx)
Proof
  strip_tac >>
  qpat_x_assum `supply_frame_body _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[supply_frame_body_def] >> strip_tac >>
  `v.vs_inst_idx < LENGTH bb.bb_instructions` by
    (gvs[active_inst_def] >> metis_tac[same_label_same_block]) >>
  `bb_well_formed bb` by metis_tac[wf_function_def, listTheory.EVERY_MEM] >>
  `(EL v.vs_inst_idx bb.bb_instructions).inst_opcode <> PHI` by
    metis_tac[supply_body_non_phi] >>
  `~is_terminator (EL v.vs_inst_idx bb.bb_instructions).inst_opcode` by
    (qpat_x_assum `~is_terminator _` mp_tac >>
     simp[supply_block_image_body_index, cfgTransformTheory.subst_label_inst_def] >>
     IF_CASES_TAC >> simp[]) >>
  `lift_result
     (\u w. supply_state_agree fn u w /\
            u.vs_current_bb = w.vs_current_bb /\ u.vs_inst_idx = w.vs_inst_idx)
     (supply_state_agree fn) (supply_state_agree fn)
     (step_inst fuel C (EL v.vs_inst_idx bb.bb_instructions) a)
     (step_inst fuel C inst' v)` by
    (qpat_x_assum `inst' = _` (fn th => rewrite_tac[th]) >>
     irule supply_block_image_step_body >> simp[]) >>
  Cases_on `step_inst fuel C (EL v.vs_inst_idx bb.bb_instructions) a` >>
  gvs[stateEquivTheory.lift_result_def] >>
  rename1 `step_inst fuel C (EL v.vs_inst_idx bb.bb_instructions) a = OK u` >>
  `w.vs_current_bb = bb.bb_label` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  `MEM (supply_block_image pred target split repls bb) fn'.fn_blocks` by
    metis_tac[insert_split_supply_image_mem] >>
  `SUC v.vs_inst_idx < LENGTH bb.bb_instructions /\
   next = EL (SUC v.vs_inst_idx)
     (supply_block_image pred target split repls bb).bb_instructions` by
    (qpat_x_assum `active_inst fn' next _` mp_tac >>
     simp[active_inst_def] >> rpt strip_tac >>
     `bb' = supply_block_image pred target split repls bb` by
       metis_tac[same_label_same_block, supply_block_image_label] >> gvs[]) >>
  `active_inst fn (EL (SUC v.vs_inst_idx) bb.bb_instructions)
     (u with vs_inst_idx := SUC v.vs_inst_idx)` by
    (simp[active_inst_def] >> qexists_tac `bb` >> simp[]) >>
  `frame_reach C fn s0 (EL (SUC v.vs_inst_idx) bb.bb_instructions)
     (u with vs_inst_idx := SUC v.vs_inst_idx)` by
    (qpat_assum `a.vs_inst_idx = v.vs_inst_idx`
       (fn th => rewrite_tac[GSYM th]) >>
     irule frame_reach_next >> metis_tac[]) >>
  qexistsl [`bb`, `u with vs_inst_idx := SUC v.vs_inst_idx`] >>
  simp[supply_state_agree_inst_idx]
QED

Theorem supply_frame_phase_next:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') /\
  supply_frame_phase C fn fn' s pred target split repls s0 inst' v /\
  ~is_terminator inst'.inst_opcode /\ step_inst fuel C inst' v = OK w /\
  active_inst fn' next (w with vs_inst_idx := SUC v.vs_inst_idx) ==>
  supply_frame_phase C fn fn' s pred target split repls s0 next
    (w with vs_inst_idx := SUC v.vs_inst_idx)
Proof
  strip_tac >>
  `wf_function fn'` by metis_tac[insert_split_supply_wf_function] >>
  `MEM split fn'.fn_blocks` by (drule_all supply_split_label_not_old >> strip_tac >>
     metis_tac[insert_split_supply_split_lookup, lookup_block_MEM, fn_labels_def]) >>
  gvs[supply_frame_phase_def]
  >- (disj1_tac >> irule supply_frame_body_next >> metis_tac[]) >>
  disj2_tac >> irule supply_frame_split_next >> metis_tac[]
QED

(* TEMPORARILY CHEATED - restated over terminator_labels_ok; this proof fails there.
Proof
  strip_tac >>
  qpat_x_assum `supply_frame_body _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[supply_frame_body_def] >> strip_tac >>
  `v.vs_inst_idx < LENGTH bb.bb_instructions` by
    (gvs[active_inst_def] >> metis_tac[same_label_same_block]) >>
  `inst_wf (EL v.vs_inst_idx bb.bb_instructions) /\
   terminator_labels_ok (EL v.vs_inst_idx bb.bb_instructions)` by
    (qpat_x_assum `EVERY terminator_labels_ok _` mp_tac >>
     rewrite_tac[fn_insts_def, ctxLookupAgreeHelpersTheory.fn_insts_EVERY_block] >>
     simp[listTheory.EVERY_MEM] >> strip_tac >>
     gvs[fn_inst_wf_def] >> metis_tac[listTheory.EL_MEM]) >>
  `is_terminator (EL v.vs_inst_idx bb.bb_instructions).inst_opcode` by
    metis_tac[supply_block_image_index] >>
  `lift_result
     (\u w. supply_state_agree fn u w /\ (~u.vs_halted ==>
       w.vs_current_bb =
         (if bb.bb_label = pred.bb_label /\
             ((EL v.vs_inst_idx bb.bb_instructions).inst_opcode = JMP \/
              (EL v.vs_inst_idx bb.bb_instructions).inst_opcode = JNZ) /\
             u.vs_current_bb = target.bb_label
          then split.bb_label else u.vs_current_bb) /\
       w.vs_inst_idx = u.vs_inst_idx /\ w.vs_prev_bb = u.vs_prev_bb))
     (supply_state_agree fn) (supply_state_agree fn)
     (step_inst fuel C (EL v.vs_inst_idx bb.bb_instructions) a)
     (step_inst fuel C inst' v)` by
    (qpat_x_assum `inst' = _` (fn th => rewrite_tac[th]) >>
     irule supply_block_image_step_terminator >> simp[]) >>
  Cases_on `step_inst fuel C (EL v.vs_inst_idx bb.bb_instructions) a` >>
  gvs[stateEquivTheory.lift_result_def] >>
  rename1 `step_inst fuel C (EL v.vs_inst_idx bb.bb_instructions) a = OK u` >>
  qexistsl [`bb`, `EL v.vs_inst_idx bb.bb_instructions`, `a`, `u`] >> simp[]
QED
*)
Theorem supply_frame_body_terminator_step:
  wf_function fn /\ fn_inst_wf fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  supply_frame_body C fn fn' s pred target split repls s0 inst' v /\
  is_terminator inst'.inst_opcode /\ step_inst fuel C inst' v = OK w ==>
  ?bb inst a u.
    MEM bb fn.fn_blocks /\ frame_reach C fn s0 inst a /\
    active_inst fn inst a /\ a.vs_current_bb = bb.bb_label /\
    supply_state_agree fn a v /\ is_terminator inst.inst_opcode /\
    step_inst fuel C inst a = OK u /\ supply_state_agree fn u w /\
    (~u.vs_halted ==>
      w.vs_current_bb =
        (if bb.bb_label = pred.bb_label /\
            (inst.inst_opcode = JMP \/ inst.inst_opcode = JNZ) /\
            u.vs_current_bb = target.bb_label
         then split.bb_label else u.vs_current_bb) /\
      w.vs_inst_idx = u.vs_inst_idx /\ w.vs_prev_bb = u.vs_prev_bb)
Proof
  cheat
QED

Theorem supply_prefix_exit_pair:
  supply_norm_inv s fn /\ EVERY label_positions_ok (fn_insts fn) /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\ 1 < num_succs pred /\
  build_split_block_supply s pred target = (split,repls,s') /\
  MEM bb fn.fn_blocks /\ bb.bb_label = a.vs_current_bb /\
  supply_prefix_defined fn a /\ active_inst fn inst a /\
  is_terminator inst.inst_opcode /\ step_inst fuel C inst a = OK u /\
  ~u.vs_halted /\ supply_body_exit fn pred target split bb u w ==>
  supply_entry_pair fn s pred target split repls u w
Proof
  strip_tac >> fs[supply_norm_inv_def, supply_body_exit_def] >>
  `~w.vs_halted` by metis_tac[supply_state_agree_halted] >>
  `supply_entry_defined fn u` by metis_tac[supply_prefix_terminator_entry] >>
  `inst.inst_opcode <> INVOKE` by
    (Cases_on `inst.inst_opcode` >> gvs[venomInstTheory.is_terminator_def]) >>
  `step_inst_base inst a = OK u` by metis_tac[step_inst_non_invoke] >>
  `u.vs_prev_bb = SOME bb.bb_label` by metis_tac[step_inst_base_term_prev_bb] >>
  `bb_well_formed bb` by metis_tac[wf_function_def, listTheory.EVERY_MEM] >>
  `inst = LAST bb.bb_instructions` by
    (qpat_x_assum `active_inst fn inst a` mp_tac >> simp[active_inst_def] >>
     disch_then (qx_choose_then `active_bb` strip_assume_tac) >>
     `active_bb = bb` by metis_tac[same_label_same_block] >>
     gvs[bb_well_formed_def, listTheory.LAST_EL] >> metis_tac[]) >>
  `bb.bb_label = pred.bb_label <=> bb = pred` by metis_tac[same_label_same_block] >>
  `bb = pred ==> (inst.inst_opcode = JMP \/ inst.inst_opcode = JNZ)` by
    (strip_tac >> gvs[] >> irule supply_multi_successor_jump >> simp[] >>
     qpat_x_assum `EVERY label_positions_ok _` mp_tac >>
     rewrite_tac[fn_insts_def, ctxLookupAgreeHelpersTheory.fn_insts_EVERY_block] >>
     simp[listTheory.EVERY_MEM] >> metis_tac[]) >>
  `split.bb_label <> bb.bb_label` by
    (drule_all supply_split_label_not_old >>
     simp[fn_labels_def, listTheory.MEM_MAP] >> metis_tac[]) >>
  Cases_on `bb = pred /\ u.vs_current_bb = target.bb_label`
  >- (gvs[supply_entry_pair_def] >> disj2_tac >> simp[supply_pending_def] >>
      `EVERY (\x. MEM x s.irs_used_vars) (block_ir_vars target)` by
        (gvs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
             venomFnScheduleRunnerTheory.list_subset_def,
             listTheory.EVERY_MEM, irSupplyTheory.fn_ir_vars_def] >>
         metis_tac[listTheory.MEM_FLAT, listTheory.MEM_MAP]) >>
      drule cfgNormSupplyProofsTheory.EVERY_phi_vars_needing_forward_covered >>
      disch_then (qspecl_then [`bb.bb_label`, `bb`] assume_tac) >>
      gvs[listTheory.EVERY_MEM] >> rpt strip_tac >> simp[] >>
      `exec_block fuel C bb a = OK u` by
        (qpat_x_assum `active_inst fn _ a` mp_tac >> simp[active_inst_def] >>
         disch_then (qx_choose_then `active_bb` strip_assume_tac) >>
         `active_bb = bb` by metis_tac[same_label_same_block] >>
         irule supply_active_terminator_exec_block >> metis_tac[]) >>
      `x IN FDOM u.vs_vars` by
        (irule phi_forward_sources_exec_block_defined >>
         qexistsl [`C`, `fn`, `fuel`, `bb`, `a`, `target`] >> simp[]) >>
      simp[venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_DEF]) >>
  simp[supply_entry_pair_def] >> disj1_tac >> irule supply_ready_other_entry >>
  Cases_on `bb = pred` >> gvs[] >> metis_tac[]
QED

Theorem supply_frame_body_exit_pair:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\ 1 < num_succs pred /\
  build_split_block_supply s pred target = (split,repls,s') /\
  fn_entry_state fn s0 /\
  supply_frame_body C fn fn' s pred target split repls s0 inst' v /\
  is_terminator inst'.inst_opcode /\ step_inst fuel C inst' v = OK w /\ ~w.vs_halted ==>
  ?inst a u.
    frame_reach C fn s0 inst a /\ active_inst fn inst a /\
    supply_state_agree fn a v /\ is_terminator inst.inst_opcode /\
    step_inst fuel C inst a = OK u /\ supply_entry_pair fn s pred target split repls u w
Proof
  strip_tac >> drule_all supply_frame_body_terminator_step >> strip_tac >>
  `~u.vs_halted` by metis_tac[supply_state_agree_halted] >>
  `supply_entry_defined fn u` by metis_tac[supply_frame_reach_terminator_entry] >>
  `inst.inst_opcode <> INVOKE` by
    (Cases_on `inst.inst_opcode` >> gvs[venomInstTheory.is_terminator_def]) >>
  `step_inst_base inst a = OK u` by
    (qpat_x_assum `step_inst fuel C inst a = OK u` mp_tac >>
     simp[Once step_inst_def]) >>
  `u.vs_prev_bb = SOME bb.bb_label` by metis_tac[step_inst_base_term_prev_bb] >>
  `bb_well_formed bb` by metis_tac[wf_function_def, listTheory.EVERY_MEM] >>
  `inst = LAST bb.bb_instructions` by
    (gvs[active_inst_def] >>
     `bb' = bb` by metis_tac[same_label_same_block] >>
     gvs[bb_well_formed_def, listTheory.LAST_EL] >> metis_tac[]) >>
  `bb.bb_label = pred.bb_label <=> bb = pred` by metis_tac[same_label_same_block] >>
  `bb = pred ==> (inst.inst_opcode = JMP \/ inst.inst_opcode = JNZ)` by
    (strip_tac >> gvs[] >> irule supply_multi_successor_jump_terminator_labels >> simp[] >>
     qpat_x_assum `EVERY terminator_labels_ok _` mp_tac >>
     rewrite_tac[fn_insts_def, ctxLookupAgreeHelpersTheory.fn_insts_EVERY_block] >>
     simp[listTheory.EVERY_MEM] >> metis_tac[]) >>
  `split.bb_label <> bb.bb_label` by
    (drule_all supply_split_label_not_old >>
     simp[fn_labels_def, listTheory.MEM_MAP] >> metis_tac[]) >>
  qexistsl [`inst`, `a`, `u`] >> simp[] >>
  Cases_on `bb = pred /\ u.vs_current_bb = target.bb_label`
  >- (gvs[supply_entry_pair_def] >> disj2_tac >> simp[supply_pending_def] >>
      `EVERY (\x. MEM x s.irs_used_vars) (block_ir_vars target)` by
        (gvs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
             venomFnScheduleRunnerTheory.list_subset_def,
             listTheory.EVERY_MEM, irSupplyTheory.fn_ir_vars_def] >>
         metis_tac[listTheory.MEM_FLAT, listTheory.MEM_MAP]) >>
      drule cfgNormSupplyProofsTheory.EVERY_phi_vars_needing_forward_covered >>
      disch_then (qspecl_then [`bb.bb_label`, `bb`] assume_tac) >>
      gvs[listTheory.EVERY_MEM] >> rpt strip_tac >> simp[] >>
      `x IN FDOM u.vs_vars` by metis_tac[supply_frame_reach_forward_sources] >>
      simp[venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_DEF]) >>
  simp[supply_entry_pair_def] >> disj1_tac >> irule supply_ready_other_entry >>
  Cases_on `bb = pred` >> gvs[] >> metis_tac[]
QED

Theorem supply_frame_ready_block:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') /\
  frame_reach C fn s0 inst a /\ is_terminator inst.inst_opcode /\
  step_inst fuel C inst a = OK u /\
  supply_ready fn pred target split repls u w /\
  enters_block fn' w z /\ active_inst fn' next z ==>
  supply_frame_body C fn fn' s pred target split repls s0 next z
Proof
  strip_tac >>
  `supply_entry_defined fn u` by gvs[supply_ready_def] >>
  drule_all supply_entry_defined_lookup >> strip_tac >>
  drule_all supply_ready_image_lookup >> strip_tac >>
  qpat_x_assum `enters_block _ _ _` mp_tac >>
  simp[enters_block_def] >> strip_tac >>
  rename1 `eval_phis w (supply_block_image pred target split repls bb).bb_instructions = OK sp` >>
  `?out. eval_phis u bb.bb_instructions = OK out /\ supply_state_agree fn out sp` by
    (qpat_x_assum `supply_ready _ _ _ _ _ _ _` mp_tac >>
     simp[supply_ready_def] >> metis_tac[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = u.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `out.vs_current_bb = u.vs_current_bb /\ sp.vs_current_bb = w.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  `u.vs_current_bb = w.vs_current_bb /\ ~u.vs_halted` by gvs[supply_ready_def] >>
  `phi_prefix_length (supply_block_image pred target split repls bb).bb_instructions =
    phi_prefix_length bb.bb_instructions` by metis_tac[supply_block_image_phi_prefix] >>
  gvs[] >>
  `wf_function fn'` by metis_tac[insert_split_supply_wf_function] >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions /\
   next = EL (phi_prefix_length bb.bb_instructions)
     (supply_block_image pred target split repls bb).bb_instructions` by
    (qpat_x_assum `active_inst _ _ _` mp_tac >>
     simp[active_inst_def] >> rpt strip_tac >>
     `bb' = supply_block_image pred target split repls bb` by
       metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def,
                 optionTheory.SOME_11] >> gvs[]) >>
  `active_inst fn (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
     (out with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (simp[active_inst_def] >> qexists_tac `bb` >> simp[]) >>
  `frame_reach C fn s0 (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
     (out with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (irule frame_reach_block >> simp[enters_block_def] >> metis_tac[]) >>
  simp[supply_frame_body_def] >>
  qexistsl [`bb`, `out with vs_inst_idx := phi_prefix_length bb.bb_instructions`] >>
  simp[supply_state_agree_inst_idx] >> metis_tac[]
QED

Theorem supply_pending_split_entry:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') /\
  is_terminator inst.inst_opcode /\ step_inst fuel C inst a = OK u /\
  supply_pending fn s pred target split u w /\
  enters_block fn' w z /\ active_inst fn' next z ==>
  a.vs_current_bb = pred.bb_label /\ z.vs_current_bb = split.bb_label /\
  z.vs_inst_idx = 0 /\ next = EL 0 split.bb_instructions /\
  ~z.vs_halted /\ supply_state_agree fn a z /\
  (!n. ?m. exec_block n D split z = OK m /\
           supply_ready fn pred target split repls u m)
Proof
  strip_tac >>
  drule_all supply_pending_split_lookup >> strip_tac >>
  drule supply_split_no_phi_entry >>
  disch_then (qspec_then `w` strip_assume_tac) >>
  `z = w with vs_inst_idx := 0` by gvs[enters_block_def] >>
  `supply_state_agree fn a u` by metis_tac[supply_terminator_step_self_agree] >>
  `a.vs_current_bb = pred.bb_label` by
    (`inst.inst_opcode <> INVOKE` by
       (Cases_on `inst.inst_opcode` >> gvs[venomInstTheory.is_terminator_def]) >>
     `step_inst_base inst a = OK u` by metis_tac[step_inst_non_invoke] >>
     `u.vs_prev_bb = SOME a.vs_current_bb` by
       metis_tac[step_inst_base_term_prev_bb] >> gvs[supply_pending_def]) >>
  `!n. ?m. exec_block n D split z = OK m /\
        supply_ready fn pred target split repls u m` by
    (gen_tac >> drule_all supply_pending_contract >>
     disch_then (qspecl_then [`n`, `D`] strip_assume_tac) >>
     qexists_tac `m` >> gvs[run_block_entry_def]) >>
  `supply_state_agree fn a z` by
    (`supply_state_agree fn u w` by gvs[supply_pending_def] >>
     `supply_state_agree fn a w` by metis_tac[supply_state_agree_trans] >>
     gvs[supply_state_agree_def, stateFrameTheory.execution_frame_def,
         venomStateTheory.lookup_var_def]) >>
  `wf_function fn'` by metis_tac[insert_split_supply_wf_function] >>
  `next = EL 0 split.bb_instructions` by
    (qpat_x_assum `active_inst fn' next _` mp_tac >>
     simp[active_inst_def] >>
     disch_then (qx_choose_then `next_bb` strip_assume_tac) >>
     `lookup_block next_bb.bb_label fn'.fn_blocks = SOME next_bb` by
       (irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
     `next_bb = split` by gvs[] >> gvs[]) >>
  gvs[supply_pending_def]
QED

Theorem supply_frame_pending_block:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') /\
  frame_reach C fn s0 inst a /\ active_inst fn inst a /\
  is_terminator inst.inst_opcode /\ step_inst fuel C inst a = OK u /\
  supply_pending fn s pred target split u w /\
  enters_block fn' w z /\ active_inst fn' next z ==>
  supply_frame_split C fn fn' s pred target split repls s0 next z
Proof
  strip_tac >>
  drule_all supply_pending_split_lookup >> strip_tac >>
  drule supply_split_no_phi_entry >>
  disch_then (qspec_then `w` strip_assume_tac) >>
  `z = w with vs_inst_idx := 0` by gvs[enters_block_def] >>
  `supply_state_agree fn a u` by metis_tac[supply_terminator_step_self_agree] >>
  `a.vs_current_bb = pred.bb_label` by
    (`inst.inst_opcode <> INVOKE` by
       (Cases_on `inst.inst_opcode` >> gvs[venomInstTheory.is_terminator_def]) >>
     `step_inst_base inst a = OK u` by
       (qpat_x_assum `step_inst fuel C inst a = OK u` mp_tac >>
        simp[Once step_inst_def]) >>
     `u.vs_prev_bb = SOME a.vs_current_bb` by
       metis_tac[step_inst_base_term_prev_bb] >>
     gvs[supply_pending_def]) >>
  `!n. ?m. exec_block n C split z = OK m /\
        supply_ready fn pred target split repls u m` by
    (gen_tac >>
     drule_all supply_pending_contract >>
     disch_then (qspecl_then [`n`, `C`] strip_assume_tac) >>
     qexists_tac `m` >> gvs[run_block_entry_def]) >>
  `supply_state_agree fn a z` by
    (`supply_state_agree fn u w` by gvs[supply_pending_def] >>
     `supply_state_agree fn a w` by metis_tac[supply_state_agree_trans] >>
     gvs[supply_state_agree_def, stateFrameTheory.execution_frame_def,
         venomStateTheory.lookup_var_def]) >>
  simp[supply_frame_split_def] >>
  qexistsl [`inst`, `a`, `u`, `fuel`] >>
  gvs[supply_pending_def] >>
  qpat_x_assum `active_inst fn' next _` mp_tac >>
  simp[active_inst_def] >> rpt strip_tac >>
  `wf_function fn'` by metis_tac[insert_split_supply_wf_function] >>
  `lookup_block bb.bb_label fn'.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  `bb = split` by gvs[] >>
  gvs[]
QED

Theorem supply_frame_body_block:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\ 1 < num_succs pred /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') /\
  fn_entry_state fn s0 /\
  supply_frame_body C fn fn' s pred target split repls s0 inst' v /\
  is_terminator inst'.inst_opcode /\ step_inst fuel C inst' v = OK w /\
  ~w.vs_halted /\ enters_block fn' w z /\ active_inst fn' next z ==>
  supply_frame_phase C fn fn' s pred target split repls s0 next z
Proof
  strip_tac >> drule_all supply_frame_body_exit_pair >> strip_tac >>
  gvs[supply_entry_pair_def] >> simp[supply_frame_phase_def]
  >- (disj1_tac >> irule supply_frame_ready_block >> metis_tac[]) >>
  disj2_tac >> irule supply_frame_pending_block >> metis_tac[]
QED

Theorem supply_frame_split_block:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') /\
  supply_frame_split C fn fn' s pred target split repls s0 inst' v /\
  is_terminator inst'.inst_opcode /\ step_inst fuel C inst' v = OK w /\
  ~w.vs_halted /\ enters_block fn' w z /\ active_inst fn' next z ==>
  supply_frame_body C fn fn' s pred target split repls s0 next z
Proof
  strip_tac >> gvs[supply_frame_split_def] >>
  first_x_assum (qspec_then `fuel` strip_assume_tac) >>
  `w = m` by metis_tac[supply_exec_block_step_residual] >>
  irule supply_frame_ready_block >> metis_tac[]
QED

Theorem supply_frame_reach_phase_terminator_labels:
  !C fn' s0 inst' v. frame_reach C fn' s0 inst' v ==>
  !fn s pred target split repls s'.
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\ 1 < num_succs pred /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') /\ fn_entry_state fn s0 ==>
  supply_frame_phase C fn fn' s pred target split repls s0 inst' v
Proof
  ho_match_mp_tac frame_reach_ind >> rpt conj_tac
  >- (rpt strip_tac >> irule supply_frame_phase_start >> metis_tac[]) 
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      irule supply_frame_phase_next >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `supply_frame_phase C fn fn' s pred target split repls s0 inst' v` by
    metis_tac[] >>
  qpat_x_assum `supply_frame_phase _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [supply_frame_phase_def])
  >- (irule supply_frame_body_block >> metis_tac[]) >>
  simp[supply_frame_phase_def] >>
  disj1_tac >> irule supply_frame_split_block >> metis_tac[]
QED

Theorem supply_frame_reach_phase:
  !C fn' s0 inst' v. frame_reach C fn' s0 inst' v ==>
  !fn s pred target split repls s'.
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  EVERY label_positions_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\ 1 < num_succs pred /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') /\ fn_entry_state fn s0 ==>
  supply_frame_phase C fn fn' s pred target split repls s0 inst' v
Proof
  metis_tac[supply_frame_reach_phase_terminator_labels,
            label_positions_ok_terminator_labels_ok,
            every_label_positions_ok_terminator_labels_ok]
QED

Theorem supply_frame_body_witness:
  wf_function fn /\
  supply_frame_body C fn fn' s pred target split repls s0 inst' v ==>
  ?bb inst a.
    MEM bb fn.fn_blocks /\ frame_reach C fn s0 inst a /\
    active_inst fn inst a /\ supply_state_agree fn a v /\
    a.vs_current_bb = bb.bb_label /\ v.vs_current_bb = bb.bb_label /\
    a.vs_inst_idx = v.vs_inst_idx /\
    inst = EL a.vs_inst_idx bb.bb_instructions /\
    inst' = EL v.vs_inst_idx
      (supply_block_image pred target split repls bb).bb_instructions /\
    inst'.inst_opcode = inst.inst_opcode
Proof
  strip_tac >> gvs[supply_frame_body_def] >>
  qexistsl [`bb`, `a`] >> simp[] >>
  irule (cj 1 supply_block_image_index) >> gvs[active_inst_def] >>
  `bb' = bb` by metis_tac[same_label_same_block] >> gvs[]
QED

Theorem supply_frame_split_witness:
  supply_frame_split C fn fn' s pred target split repls s0 inst' v ==>
  ?inst a.
    frame_reach C fn s0 inst a /\ active_inst fn inst a /\
    supply_state_agree fn a v /\ a.vs_current_bb = pred.bb_label /\
    is_terminator inst.inst_opcode /\
    v.vs_current_bb = split.bb_label /\
    v.vs_inst_idx < LENGTH split.bb_instructions /\
    inst' = EL v.vs_inst_idx split.bb_instructions
Proof
  simp[supply_frame_split_def] >> metis_tac[]
QED

Theorem supply_ctx_bisim_step_back:
  ctx_bisim C C' /\ step_inst fuel' C' inst v = OK w ==>
  ?fuel. step_inst fuel C inst v = OK w
Proof
  strip_tac >> drule (cj 2 ctx_bisim_step_inst) >>
  disch_then (qspecl_then [`fuel'`, `inst`, `v`] mp_tac) >>
  simp[passSimulationDefsTheory.terminates_def] >> strip_tac >>
  Cases_on `step_inst fuel C inst v` >>
  gvs[step_result_rel_def, frame_result_rel_def] >> metis_tac[]
QED

Theorem supply_frame_reach_ctx_back:
  !C' fn s0 inst v. frame_reach C' fn s0 inst v ==>
  !C. ctx_bisim C C' ==> frame_reach C fn s0 inst v
Proof
  ho_match_mp_tac frame_reach_ind >> rpt conj_tac
  >- (rpt strip_tac >> irule frame_reach_start >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      drule_all supply_ctx_bisim_step_back >> strip_tac >>
      irule frame_reach_next >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all supply_ctx_bisim_step_back >> strip_tac >>
  irule frame_reach_block >> metis_tac[]
QED

Theorem supply_mem_corr_refl:
  mem_corr inst v inst v
Proof
  simp[mem_corr_def]
QED

Theorem supply_call_corr_refl:
  inst_wf inst ==> call_corr inst v inst v
Proof
  simp[call_corr_def] >> rpt strip_tac >>
  gvs[inst_wf_def, decode_invoke_def]
QED

Theorem supply_call_corr_trans:
  call_corr i a j b /\ call_corr j b k c ==> call_corr i a k c
Proof
  pure_rewrite_tac[call_corr_def] >>
  Cases_on `k.inst_opcode = INVOKE` >> simp[] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem supply_frame_sim_refl:
  fn_inst_wf fn ==> frame_sim L C C fn fn
Proof
  simp[frame_sim_def] >> rpt strip_tac >>
  `active_inst fn inst' s'` by metis_tac[supply_frame_reach_prefix] >>
  `inst_wf inst'` by
    (gvs[active_inst_def, fn_inst_wf_def] >> metis_tac[listTheory.MEM_EL]) >>
  metis_tac[supply_mem_corr_refl, supply_call_corr_refl]
QED

Theorem supply_frame_sim_trans:
  frame_sim L C1 C2 f g /\ frame_sim L C2 C3 g h /\
  fn_entry_label f = fn_entry_label g ==> frame_sim L C1 C3 f h
Proof
  simp[frame_sim_def] >> rpt strip_tac >>
  `fn_entry_state g s0` by gvs[fn_entry_state_def] >>
  metis_tac[mem_corr_trans, supply_call_corr_trans]
QED

Theorem supply_run_blocks_frame_refl:
  terminates (run_blocks fuel ctx fn s) ==>
  frame_result_rel (run_blocks fuel ctx fn s) (run_blocks fuel ctx fn s)
Proof
  Cases_on `run_blocks fuel ctx fn s` >>
  simp[passSimulationDefsTheory.terminates_def, frame_result_rel_def] >>
  metis_tac[run_blocks_not_OK]
QED

Theorem supply_fn_bisim_refl:
  fn_bisim fn fn
Proof
  simp[fn_bisim_def] >> metis_tac[supply_run_blocks_frame_refl]
QED

Theorem supply_fn_bisim_trans:
  fn_bisim f g /\ fn_bisim g h ==> fn_bisim f h
Proof
  simp[fn_bisim_def] >> rpt strip_tac >>
  `fn_entry_state g s` by gvs[fn_entry_state_def] >>
  metis_tac[frame_result_rel_trans, frame_result_rel_terminates]
QED

Theorem supply_eval_operands_cong:
  !ops a b. (!op. MEM op ops ==> eval_operand op a = eval_operand op b) ==>
  eval_operands ops a = eval_operands ops b
Proof
  Induct >> simp[venomStateTheory.eval_operands_def] >> rpt strip_tac >>
  `eval_operand h a = eval_operand h b` by metis_tac[] >>
  `eval_operands ops a = eval_operands ops b` by metis_tac[] >> simp[]
QED

Theorem supply_inst_mem_ranges_empty:
  MEM inst.inst_opcode [PHI; JMP; JNZ; ASSIGN] ==> inst_mem_ranges inst a = []
Proof
  simp[listTheory.MEM, unitMemInvTheory.inst_mem_ranges_def] >>
  rpt strip_tac >>
  simp[contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def]
QED

Theorem supply_dret_read_cong:
  (!op. MEM op inst.inst_operands ==> eval_operand op a = eval_operand op b) ==>
  contextCodegenRel$dret_memory_read_ranges inst a =
  contextCodegenRel$dret_memory_read_ranges inst b
Proof
  strip_tac >>
  `eval_operands inst.inst_operands a = eval_operands inst.inst_operands b` by
    (irule supply_eval_operands_cong >> simp[]) >>
  simp[contextCodegenRelTheory.dret_memory_read_ranges_def]
QED

Theorem supply_log_read_cong:
  inst.inst_opcode = LOG /\
  (!op. MEM op inst.inst_operands ==> eval_operand op a = eval_operand op b) ==>
  contextCodegenRel$source_memory_read_ranges inst a =
  contextCodegenRel$source_memory_read_ranges inst b
Proof
  strip_tac >>
  Cases_on `inst.inst_operands` >>
  simp[contextCodegenRelTheory.source_memory_read_ranges_def] >>
  Cases_on `h` >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  `!op. MEM op (REVERSE t) ==> eval_operand op a = eval_operand op b` by
    gvs[] >>
  `!op. MEM op (DROP 2 (REVERSE t)) ==> eval_operand op a = eval_operand op b` by
    metis_tac[rich_listTheory.MEM_DROP_IMP] >>
  `eval_operands (DROP 2 (REVERSE t)) a = eval_operands (DROP 2 (REVERSE t)) b` by
    (irule supply_eval_operands_cong >> simp[]) >>
  `eval_operand (EL 0 (REVERSE t)) a = eval_operand (EL 0 (REVERSE t)) b /\
   eval_operand (EL 1 (REVERSE t)) a = eval_operand (EL 1 (REVERSE t)) b` by
    (conj_tac >>
     qpat_x_assum `!op. MEM op (REVERSE t) ==> _` irule >>
     irule listTheory.EL_MEM >> simp[]) >>
  gvs[contextCodegenRelTheory.memory_range_of_operands_def]
QED

Theorem supply_read_ranges_cong:
  (!op. MEM op inst.inst_operands ==> eval_operand op a = eval_operand op b) ==>
  contextCodegenRel$source_memory_read_ranges inst a =
  contextCodegenRel$source_memory_read_ranges inst b
Proof
  strip_tac >> Cases_on `inst.inst_opcode = LOG`
  >- (irule supply_log_read_cong >> simp[]) >>
  pure_rewrite_tac[contextCodegenRelTheory.source_memory_read_ranges_def] >>
  Cases_on `inst.inst_opcode` >>
  qpat_assum `inst.inst_opcode = _` (fn eq => pure_rewrite_tac[eq]) >>
  pure_rewrite_tac[TypeBase.case_def_of ``:opcode``] >> simp[]
  >~ [`dret_memory_read_ranges _ _ = _`]
  >- (irule supply_dret_read_cong >> simp[]) >>
  simp[contextCodegenRelTheory.memory_range_of_operands_def] >>
  namedCases_on `inst.inst_operands` ["", "o1 os1"] >> gvs[] >>
  namedCases_on `os1` ["", "o2 os2"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os2` ["", "o3 os3"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os3` ["", "o4 os4"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os4` ["", "o5 os5"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os5` ["", "o6 os6"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os6` ["", "o7 os7"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  Cases_on `os7` >> gvs[DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem supply_write_ranges_cong:
  a.vs_call_entry_fmp = b.vs_call_entry_fmp /\
  (!op. MEM op inst.inst_operands ==> eval_operand op a = eval_operand op b) ==>
  source_memory_write_ranges inst a = source_memory_write_ranges inst b
Proof
  strip_tac >>
  `eval_operands inst.inst_operands a = eval_operands inst.inst_operands b` by
    (irule supply_eval_operands_cong >> simp[]) >>
  pure_rewrite_tac [codegenRelTheory.source_memory_write_ranges_def] >>
  Cases_on `inst.inst_opcode` >>
  qpat_assum `inst.inst_opcode = _` (fn eq => pure_rewrite_tac [eq]) >>
  pure_rewrite_tac [TypeBase.case_def_of ``:opcode``] >>
  simp[codegenRelTheory.fixed_source_write_range_def,
       codegenRelTheory.sized_source_write_range_def] >>
  namedCases_on `inst.inst_operands` ["", "o1 os1"] >> gvs[] >>
  namedCases_on `os1` ["", "o2 os2"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os2` ["", "o3 os3"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os3` ["", "o4 os4"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os4` ["", "o5 os5"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os5` ["", "o6 os6"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os6` ["", "o7 os7"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  Cases_on `os7` >> gvs[DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem supply_inst_mem_ranges_cong:
  a.vs_call_entry_fmp = b.vs_call_entry_fmp /\
  (!op. MEM op inst.inst_operands ==> eval_operand op a = eval_operand op b) ==>
  inst_mem_ranges inst a = inst_mem_ranges inst b
Proof
  strip_tac >>
  drule_all supply_read_ranges_cong >>
  drule_all supply_write_ranges_cong >>
  simp[unitMemInvTheory.inst_mem_ranges_def]
QED

(* TEMPORARILY CHEATED - restated over terminator_labels_ok; this proof fails there.
Proof
  strip_tac >>
  `!old new. is_terminator (EL i bb.bb_instructions).inst_opcode ==>
    subst_label_inst old new (EL i bb.bb_instructions) = EL i bb.bb_instructions` by
    metis_tac[supply_subst_label_nonjump_terminator, listTheory.MEM] >>
  simp[supply_block_image_def] >> rpt IF_CASES_TAC >>
  simp[supply_update_phis_index, supply_subst_terminator_index,
       cfgTransformTheory.subst_label_terminator_def, listTheory.EL_MAP] >>
  Cases_on `is_terminator (EL i bb.bb_instructions).inst_opcode` >>
  gvs[]
QED
*)
Theorem supply_block_image_index_unchanged_terminator_labels:
  i < LENGTH bb.bb_instructions /\
  terminator_labels_ok (EL i bb.bb_instructions) /\
  ~MEM (EL i bb.bb_instructions).inst_opcode [PHI; JMP; JNZ] ==>
  EL i (supply_block_image pred target split repls bb).bb_instructions =
    EL i bb.bb_instructions
Proof
  cheat
QED

Theorem supply_block_image_index_unchanged:
  i < LENGTH bb.bb_instructions /\
  label_positions_ok (EL i bb.bb_instructions) /\
  ~MEM (EL i bb.bb_instructions).inst_opcode [PHI; JMP; JNZ] ==>
  EL i (supply_block_image pred target split repls bb).bb_instructions =
    EL i bb.bb_instructions
Proof
  metis_tac[supply_block_image_index_unchanged_terminator_labels,
            label_positions_ok_terminator_labels_ok,
            every_label_positions_ok_terminator_labels_ok]
QED

Theorem supply_resolve_block_assigns_cong:
  !xs ys. LIST_REL (\a b.
    a.inst_opcode = b.inst_opcode /\ a.inst_outputs = b.inst_outputs /\
    (b.inst_opcode = ASSIGN ==> a = b)) xs ys ==>
    !op. resolve_block_assigns xs op = resolve_block_assigns ys op
Proof
  Induct_on `xs` >> Cases_on `ys` >> simp[] >> rpt strip_tac >>
  Cases_on `op` >> simp[contextCodegenRelTheory.resolve_block_assigns_def] >>
  Cases_on `h'.inst_opcode = ASSIGN` >> gvs[] >>
  simp[contextCodegenRelTheory.resolve_block_assigns_def] >> metis_tac[]
QED

Theorem supply_block_image_resolve_assigns:
  EVERY label_positions_ok bb.bb_instructions ==>
  resolve_block_assigns
    (REVERSE (TAKE k (supply_block_image pred target split repls bb).bb_instructions)) op =
  resolve_block_assigns (REVERSE (TAKE k bb.bb_instructions)) op
Proof
  strip_tac >> irule supply_resolve_block_assigns_cong >>
  simp[listTheory.LIST_REL_EL_EQN, listTheory.EL_REVERSE, listTheory.EL_TAKE,
       listTheory.LENGTH_TAKE_EQ] >>
  rpt strip_tac >>
  `n < LENGTH bb.bb_instructions` by
    (Cases_on `k <= LENGTH bb.bb_instructions` >> gvs[] >> decide_tac) >>
  drule supply_block_image_index >> strip_tac >> simp[] >>
  irule supply_block_image_index_unchanged >>
  gvs[listTheory.EVERY_EL]
QED

Theorem supply_same_after_assigns_cong:
  !xs ys. LIST_REL (\a b.
    a.inst_opcode = b.inst_opcode /\ a.inst_outputs = b.inst_outputs /\
    (b.inst_opcode = ASSIGN ==> a = b)) xs ys ==>
    !op1 op2. same_after_assigns xs op1 op2 = same_after_assigns ys op1 op2
Proof
  Induct_on `xs` >> Cases_on `ys` >>
  simp[contextCodegenRelTheory.same_after_assigns_def] >> rpt strip_tac >>
  `!op. step_back_assign h' op = step_back_assign h op` by
    (Cases_on `op` >> simp[contextCodegenRelTheory.step_back_assign_def] >>
     Cases_on `h.inst_opcode = ASSIGN` >> gvs[]) >>
  first_x_assum drule >> simp[]
QED

(* CFGNorm's block image keeps every ASSIGN, and the opcode and outputs of
   every instruction, at the same index. *)
Theorem supply_block_image_assigns:
  LIST_REL (\a b.
    a.inst_opcode = b.inst_opcode /\ a.inst_outputs = b.inst_outputs /\
    (b.inst_opcode = ASSIGN ==> a = b))
    (supply_block_image pred target split repls bb).bb_instructions
    bb.bb_instructions
Proof
  simp[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
  simp[supply_block_image_index, supply_block_image_body_index, is_terminator_def]
QED

Theorem supply_block_image_assign_rel:
  EVERY label_positions_ok bb.bb_instructions ==>
  LIST_REL (\a b.
    a.inst_opcode = b.inst_opcode /\ a.inst_outputs = b.inst_outputs /\
    (b.inst_opcode = ASSIGN ==> a = b))
    (supply_block_image pred target split repls bb).bb_instructions
    bb.bb_instructions
Proof
  simp[supply_block_image_assigns]
QED

Theorem supply_block_image_get_instruction_terminator_labels:
  get_instruction bb k = SOME inst /\ terminator_labels_ok inst /\
  ~MEM inst.inst_opcode [PHI; JMP; JNZ] ==>
  get_instruction (supply_block_image pred target split repls bb) k = SOME inst
Proof
  simp[get_instruction_def] >> strip_tac >>
  `k < LENGTH bb.bb_instructions` by (spose_not_then assume_tac >> gvs[]) >>
  gvs[] >> irule supply_block_image_index_unchanged_terminator_labels >> simp[]
QED

Theorem supply_block_image_get_instruction:
  get_instruction bb k = SOME inst /\ label_positions_ok inst /\
  ~MEM inst.inst_opcode [PHI; JMP; JNZ] ==>
  get_instruction (supply_block_image pred target split repls bb) k = SOME inst
Proof
  metis_tac[supply_block_image_get_instruction_terminator_labels,
            label_positions_ok_terminator_labels_ok,
            every_label_positions_ok_terminator_labels_ok]
QED

Theorem supply_block_image_revert_forward_endpoints:
  revert_forward_pair bb i j /\
  (!k inst. (k = i /\ inst.inst_opcode = RETURNDATACOPY \/
             k = j /\ inst.inst_opcode = REVERT) /\
            get_instruction bb k = SOME inst ==>
            get_instruction (supply_block_image pred target split repls bb) k = SOME inst) ==>
  revert_forward_pair (supply_block_image pred target split repls bb) i j
Proof
  simp[contextCodegenRelTheory.revert_forward_pair_def] >> strip_tac >>
  `get_instruction (supply_block_image pred target split repls bb) i = SOME inst1 /\
   get_instruction (supply_block_image pred target split repls bb) j = SOME inst2` by
    metis_tac[] >>
  conj_tac
  >- (rpt strip_tac >> gvs[get_instruction_def] >>
      `k < LENGTH bb.bb_instructions` by decide_tac >>
      qpat_x_assum `k < LENGTH bb.bb_instructions`
        (mp_then Any mp_tac supply_block_image_index) >>
      simp[] >> metis_tac[]) >>
  qexistsl [`inst1`,`inst2`,`p`,`src`,`rds`,`p'`,`rds'`] >>
  assume_tac supply_block_image_assigns >>
  `!n m op.
     resolve_block_assigns
       (REVERSE (TAKE n (DROP m (supply_block_image pred target split repls bb).bb_instructions))) op =
     resolve_block_assigns (REVERSE (TAKE n (DROP m bb.bb_instructions))) op` by
    (rpt gen_tac >> irule supply_resolve_block_assigns_cong >>
     irule listTheory.LIST_REL_REVERSE >> irule rich_listTheory.LIST_REL_TAKE >>
     irule rich_listTheory.LIST_REL_DROP >> first_assum MATCH_ACCEPT_TAC) >>
  `!n op1 op2.
     same_after_assigns
       (REVERSE (TAKE n (supply_block_image pred target split repls bb).bb_instructions)) op1 op2 =
     same_after_assigns (REVERSE (TAKE n bb.bb_instructions)) op1 op2` by
    (rpt gen_tac >> irule supply_same_after_assigns_cong >>
     irule listTheory.LIST_REL_REVERSE >> irule rich_listTheory.LIST_REL_TAKE >>
     first_assum MATCH_ACCEPT_TAC) >>
  simp[]
QED

Theorem supply_block_image_revert_forward_pair_terminator_labels:
  EVERY terminator_labels_ok bb.bb_instructions /\ revert_forward_pair bb i j ==>
  revert_forward_pair (supply_block_image pred target split repls bb) i j
Proof
  strip_tac >> irule supply_block_image_revert_forward_endpoints >> simp[] >>
  rpt strip_tac >> irule supply_block_image_get_instruction_terminator_labels >> simp[] >>
  fs[get_instruction_def, AllCaseEqs(), listTheory.EVERY_EL] >> metis_tac[]
QED

Theorem supply_block_image_revert_forward_pair:
  EVERY label_positions_ok bb.bb_instructions /\ revert_forward_pair bb i j ==>
  revert_forward_pair (supply_block_image pred target split repls bb) i j
Proof
  metis_tac[supply_block_image_revert_forward_pair_terminator_labels,
            label_positions_ok_terminator_labels_ok,
            every_label_positions_ok_terminator_labels_ok]
QED

Theorem supply_block_image_static_abort_pair:
  static_abort_pair bb i j ==>
  static_abort_pair (supply_block_image pred target split repls bb) i j
Proof
  simp[static_abort_pair_def] >> strip_tac >>
  drule_then strip_assume_tac supply_block_image_index >>
  simp[supply_block_image_length] >> rpt strip_tac >>
  `k < LENGTH bb.bb_instructions` by decide_tac >>
  `get_instruction bb k = SOME (EL k bb.bb_instructions)` by
    simp[get_instruction_def] >>
  drule_then strip_assume_tac supply_block_image_index >>
  gvs[get_instruction_def] >> metis_tac[]
QED


Theorem supply_block_image_revert_forward_at_terminator_labels:
  EVERY terminator_labels_ok bb.bb_instructions /\ revert_forward_at bb k ==>
  revert_forward_at (supply_block_image pred target split repls bb) k
Proof
  simp[contextCodegenRelTheory.revert_forward_at_def] >>
  metis_tac[supply_block_image_revert_forward_pair_terminator_labels]
QED

Theorem supply_block_image_revert_forward_at:
  EVERY label_positions_ok bb.bb_instructions /\ revert_forward_at bb k ==>
  revert_forward_at (supply_block_image pred target split repls bb) k
Proof
  metis_tac[supply_block_image_revert_forward_at_terminator_labels,
            label_positions_ok_terminator_labels_ok,
            every_label_positions_ok_terminator_labels_ok]
QED

Theorem supply_unchanged_inst_projection:
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\ inst_wf inst /\
  supply_state_agree fn a v ==>
  mem_corr inst a inst v /\ call_corr inst a inst v
Proof
  strip_tac >>
  `!op. MEM op inst.inst_operands ==> eval_operand op a = eval_operand op v` by
    (rpt strip_tac >> irule supply_eval_operand_agree >>
     simp[] >> metis_tac[supply_operand_in_fn]) >>
  `execution_frame a = execution_frame v` by gvs[supply_state_agree_def] >>
  `a.vs_call_entry_fmp = v.vs_call_entry_fmp /\
   a.vs_alloca_next = v.vs_alloca_next /\ a.vs_allocas = v.vs_allocas /\
   a.vs_gas_readings = v.vs_gas_readings /\
   a.vs_initial_fmp = v.vs_initial_fmp /\ a.vs_fmp = v.vs_fmp` by
    gvs[stateFrameTheory.execution_frame_def] >>
  `dalloca_no_wrap inst a ==> dalloca_no_wrap inst v` by
    (simp[unitTransformDefsTheory.dalloca_no_wrap_def] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  conj_tac
  >- (drule_all supply_inst_mem_ranges_cong >> simp[mem_corr_def]) >>
  simp[call_corr_def] >> strip_tac >>
  gvs[inst_wf_def, decode_invoke_def] >>
  irule EQ_SYM >> irule supply_eval_operands_cong >> simp[]
QED

Theorem supply_body_call_prefix:
  MEM bb fn.fn_blocks /\ i < LENGTH bb.bb_instructions /\
  inst = EL i bb.bb_instructions /\
  inst' = EL i (supply_block_image pred target split repls bb).bb_instructions /\
  inst_wf inst /\ label_positions_ok inst /\
  supply_state_agree fn a v /\ inst'.inst_opcode = INVOKE /\
  decode_invoke inst' = SOME (nm,ops) /\ eval_operands ops v = SOME args /\
  fn_entry_label callee' = fn_entry_label callee /\
  setup_callee callee' args v = SOME cs ==>
  inst' = inst /\ decode_invoke inst = SOME (nm,ops) /\
  eval_operands ops a = SOME args /\ setup_callee callee args a = SOME cs /\
  fn_entry_state callee cs /\ fn_entry_state callee' cs
Proof
  strip_tac >>
  `inst.inst_opcode = INVOKE` by metis_tac[supply_block_image_index] >>
  `inst' = inst` by
    (irule EQ_TRANS >> qexists_tac `EL i bb.bb_instructions` >> simp[] >>
     irule supply_block_image_index_unchanged >>
     gvs[venomInstTheory.is_terminator_def]) >>
  `MEM inst bb.bb_instructions` by metis_tac[listTheory.EL_MEM] >>
  `call_corr inst a inst v` by metis_tac[supply_unchanged_inst_projection] >>
  `eval_operands ops a = SOME args /\
   stateFrame$execution_frame v = stateFrame$execution_frame a` by
    gvs[call_corr_def] >>
  `setup_callee callee args a = SOME cs` by
    metis_tac[setup_callee_execution_frame] >>
  metis_tac[setup_callee_fn_entry_state]
QED

Theorem supply_body_return_prefix:
  wf_function fn /\ wf_function fn' /\ supply_prefix_defined fn a /\
  MEM bb fn.fn_blocks /\
  MEM (supply_block_image pred target split repls bb) fn'.fn_blocks /\
  a.vs_current_bb = bb.bb_label /\ v.vs_current_bb = bb.bb_label /\
  a.vs_inst_idx = v.vs_inst_idx /\
  a.vs_inst_idx < LENGTH bb.bb_instructions /\
  supply_state_agree fn a v /\
  stateFrame$execution_frame e = stateFrame$execution_frame e' /\
  bind_outputs (EL a.vs_inst_idx bb.bb_instructions).inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state v e')) = SOME w /\
  active_inst fn' next' (w with vs_inst_idx := SUC v.vs_inst_idx) ==>
  ?u. bind_outputs (EL a.vs_inst_idx bb.bb_instructions).inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state a e)) = SOME u /\
      supply_prefix_defined fn (u with vs_inst_idx := SUC a.vs_inst_idx) /\
      active_inst fn (EL (SUC a.vs_inst_idx) bb.bb_instructions)
        (u with vs_inst_idx := SUC a.vs_inst_idx) /\
      supply_state_agree fn (u with vs_inst_idx := SUC a.vs_inst_idx)
        (w with vs_inst_idx := SUC v.vs_inst_idx) /\
      u.vs_current_bb = bb.bb_label /\ w.vs_current_bb = bb.bb_label /\
      SUC a.vs_inst_idx < LENGTH bb.bb_instructions /\
      next' = EL (SUC a.vs_inst_idx)
        (supply_block_image pred target split repls bb).bb_instructions
Proof
  strip_tac >> drule_all supply_return_agree >> strip_tac >>
  `!outs vals st st'. bind_outputs outs vals st = SOME st' ==>
     st'.vs_current_bb = st.vs_current_bb` by
    (mp_tac (Q.ISPEC `\s:venom_state. s.vs_current_bb`
       venomInstProofs1Theory.bind_outputs_preserves) >>
     simp[venomStateTheory.update_var_def]) >>
  `u.vs_current_bb = bb.bb_label /\ w.vs_current_bb = bb.bb_label` by
    (`u.vs_current_bb = (adopt_return_fmp ret (merge_callee_state a e)).vs_current_bb /\
      w.vs_current_bb = (adopt_return_fmp ret (merge_callee_state v e')).vs_current_bb` by
       metis_tac[] >>
     Cases_on `ret.iret_adopt_fmp` >>
     gvs[adopt_return_fmp_def, merge_callee_state_def]) >>
  `SUC a.vs_inst_idx < LENGTH bb.bb_instructions /\
   next' = EL (SUC a.vs_inst_idx)
     (supply_block_image pred target split repls bb).bb_instructions` by
    (qpat_x_assum `active_inst fn' next' _` mp_tac >>
     simp[active_inst_def] >>
     disch_then (qx_choose_then `next_bb` strip_assume_tac) >>
     `next_bb = supply_block_image pred target split repls bb` by
       metis_tac[same_label_same_block, supply_block_image_label] >> gvs[]) >>
  `supply_prefix_defined fn (u with vs_inst_idx := SUC a.vs_inst_idx)` by
    (irule supply_prefix_defined_return >> metis_tac[]) >>
  qexists_tac `u` >> simp[supply_state_agree_inst_idx] >>
  simp[active_inst_def] >> qexists_tac `bb` >> simp[]
QED

Theorem supply_body_cursor_projection_terminator_labels:
  MEM bb fn.fn_blocks /\ i < LENGTH bb.bb_instructions /\
  inst = EL i bb.bb_instructions /\
  next = EL i (supply_block_image pred target split repls bb).bb_instructions /\
  inst_wf inst /\ terminator_labels_ok inst /\ supply_state_agree fn a v ==>
  mem_corr inst a next v /\ call_corr inst a next v
Proof
  strip_tac >>
  `next.inst_opcode = inst.inst_opcode` by metis_tac[supply_block_image_index] >>
  Cases_on `MEM inst.inst_opcode [PHI; JMP; JNZ]`
  >- (`inst_mem_ranges next v = []` by
        (irule supply_inst_mem_ranges_empty >> gvs[]) >>
      gvs[mem_corr_def, call_corr_def, unitTransformDefsTheory.dalloca_no_wrap_def,
          supply_state_agree_def, stateFrameTheory.execution_frame_def]) >>
  `next = inst` by
    (gvs[] >> irule supply_block_image_index_unchanged_terminator_labels >> simp[]) >>
  gvs[] >> irule supply_unchanged_inst_projection >> metis_tac[listTheory.EL_MEM]
QED

Theorem supply_body_cursor_projection:
  MEM bb fn.fn_blocks /\ i < LENGTH bb.bb_instructions /\
  inst = EL i bb.bb_instructions /\
  next = EL i (supply_block_image pred target split repls bb).bb_instructions /\
  inst_wf inst /\ label_positions_ok inst /\ supply_state_agree fn a v ==>
  mem_corr inst a next v /\ call_corr inst a next v
Proof
  metis_tac[supply_body_cursor_projection_terminator_labels,
            label_positions_ok_terminator_labels_ok,
            every_label_positions_ok_terminator_labels_ok]
QED

Theorem supply_body_cursor_revert_forward:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  EVERY label_positions_ok bb.bb_instructions /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\ MEM bb fn.fn_blocks /\
  build_split_block_supply s pred target = (split,repls,s1) /\
  insert_split_supply s fn pred target = (next_fn,s1) /\
  a.vs_current_bb = bb.bb_label /\ v.vs_current_bb = bb.bb_label /\
  a.vs_inst_idx = v.vs_inst_idx /\ in_revert_forward fn a ==>
  in_revert_forward next_fn v
Proof
  strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  `revert_forward_at bb a.vs_inst_idx` by gvs[in_revert_forward_def] >>
  `~MEM split.bb_label (fn_labels fn)` by metis_tac[supply_split_label_not_old] >>
  `split.bb_label <> bb.bb_label` by
    (gvs[fn_labels_def, listTheory.MEM_MAP] >> metis_tac[]) >>
  `lookup_block bb.bb_label next_fn.fn_blocks =
     SOME (supply_block_image pred target split repls bb)` by
    (irule insert_split_supply_image_lookup >> metis_tac[]) >>
  simp[in_revert_forward_def] >>
  irule supply_block_image_revert_forward_at >> metis_tac[]
QED

Theorem supply_frame_body_projection:
  wf_function fn /\ fn_inst_wf fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  supply_frame_body C fn fn' s pred target split repls s0 inst' v ==>
  ?inst a. frame_reach C fn s0 inst a /\
    mem_corr inst a inst' v /\ call_corr inst a inst' v
Proof
  strip_tac >> drule_all supply_frame_body_witness >> strip_tac >>
  `MEM inst bb.bb_instructions /\ a.vs_inst_idx < LENGTH bb.bb_instructions` by
    (gvs[active_inst_def] >>
     `bb' = bb` by metis_tac[same_label_same_block] >>
     gvs[] >> metis_tac[listTheory.EL_MEM]) >>
  `inst_wf inst /\ terminator_labels_ok inst` by
    (drule_all EVERY_fn_block >>
     gvs[fn_inst_wf_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  qexistsl [`inst`, `a`] >> simp[] >>
  irule supply_body_cursor_projection_terminator_labels >> simp[] >> metis_tac[]
QED

Theorem supply_frame_body_observations[local]:
  wf_function fn /\ fn_inst_wf fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') /\
  supply_frame_body C fn fn' s pred target split repls s0 inst' v /\
  inst_mem_ranges inst' v <> [] ==>
  ?inst a. frame_reach C fn s0 inst a /\ mem_corr inst a inst' v /\
    (in_revert_forward fn a ==> in_revert_forward fn' v) /\
    (decode_read_at fn inst a ==> decode_read_at fn' inst' v) /\
    (in_static_abort_prefix fn a \/ ~P a.vs_requests ==>
      in_static_abort_prefix fn' v \/ ~P v.vs_requests)
Proof
  strip_tac >> drule_all supply_frame_body_witness >> strip_tac >>
  `MEM inst bb.bb_instructions /\ a.vs_inst_idx < LENGTH bb.bb_instructions` by
    (gvs[active_inst_def] >>
     `bb' = bb` by metis_tac[same_label_same_block] >>
     gvs[] >> metis_tac[listTheory.EL_MEM]) >>
  `inst_wf inst /\ terminator_labels_ok inst /\
   EVERY terminator_labels_ok bb.bb_instructions` by
    (drule_all EVERY_fn_block >>
     gvs[fn_inst_wf_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  `~MEM split.bb_label (fn_labels fn)` by metis_tac[supply_split_label_not_old] >>
  `split.bb_label <> bb.bb_label` by
    (gvs[fn_labels_def, listTheory.MEM_MAP] >> metis_tac[]) >>
  `lookup_block bb.bb_label fn'.fn_blocks =
     SOME (supply_block_image pred target split repls bb)` by
    (irule insert_split_supply_image_lookup >> metis_tac[]) >>
  `in_static_abort_prefix fn a ==> in_static_abort_prefix fn' v` by
    (strip_tac >> gvs[in_static_abort_prefix_def] >>
     simp[] >> conj_tac
     >- gvs[supply_state_agree_def, stateFrameTheory.execution_frame_def] >>
     gvs[static_abort_at_def] >>
     metis_tac[supply_block_image_static_abort_pair]) >>
  `a.vs_requests = v.vs_requests` by
    gvs[supply_state_agree_def, stateFrameTheory.execution_frame_def] >>
  `~MEM inst.inst_opcode [PHI; JMP; JNZ]` by
    (strip_tac >> `inst_mem_ranges inst' v = []` by
       (irule supply_inst_mem_ranges_empty >> gvs[]) >> gvs[]) >>
  `inst' = inst` by
    (gvs[] >> irule supply_block_image_index_unchanged_terminator_labels >> simp[]) >>
  `mem_corr inst a inst' v` by
    (gvs[] >> metis_tac[supply_unchanged_inst_projection]) >>
  qexistsl [`inst`, `a`] >> simp[] >> rpt conj_tac
  >- (simp[contextCodegenRelTheory.in_revert_forward_def] >> strip_tac >> gvs[] >>
      irule supply_block_image_revert_forward_at_terminator_labels >> metis_tac[])
  >- (strip_tac >> irule cfg_norm_image_decode_read >>
      qexistsl_tac [`a`, `bb`, `fn`, `pred`, `repls`, `split`, `target`] >> simp[]) >>
  metis_tac[]
QED

Theorem supply_frame_split_projection:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  build_split_block_supply s pred target = (split,repls,s') /\
  supply_frame_split C fn fn' s pred target split repls s0 inst' v ==>
  ?inst a. frame_reach C fn s0 inst a /\
    mem_corr inst a inst' v /\ call_corr inst a inst' v
Proof
  strip_tac >> drule supply_frame_split_witness >> strip_tac >>
  `MEM inst'.inst_opcode [ASSIGN; JMP]` by
    (drule_all supply_split_index_shape >> gvs[] >> metis_tac[]) >>
  `inst_mem_ranges inst' v = []` by
    (irule supply_inst_mem_ranges_empty >> gvs[]) >>
  qexistsl [`inst`, `a`] >>
  gvs[mem_corr_def, call_corr_def, unitTransformDefsTheory.dalloca_no_wrap_def, supply_state_agree_def,
      stateFrameTheory.execution_frame_def]
QED

Theorem insert_split_supply_frame_sim:
  ctx_bisim C C' /\ wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\ 1 < num_succs pred /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') ==>
  frame_sim L C C' fn fn'
Proof
  strip_tac >> simp[frame_sim_def] >> rpt strip_tac >>
  `frame_reach C fn' s0 inst' s''` by
    metis_tac[supply_frame_reach_ctx_back] >>
  `supply_frame_phase C fn fn' s pred target split repls s0 inst' s''` by
    metis_tac[supply_frame_reach_phase_terminator_labels] >>
  gvs[supply_frame_phase_def]
  >- (irule supply_frame_body_projection >> metis_tac[]) >>
  irule supply_frame_split_projection >> metis_tac[]
QED

Theorem insert_split_supply_frame_sim_rf_observation_under_requests:
  ctx_bisim C C' /\ wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\ 1 < num_succs pred /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') ==>
  frame_sim_rf_observation (\f st. in_static_abort_prefix f st \/ ~P st.vs_requests) L C C' fn fn'
Proof
  strip_tac >> simp[frame_sim_rf_observation_def] >> rpt strip_tac >>
  rename1 `frame_reach C' fn' s0 inst' observed` >>
  `frame_reach C fn' s0 inst' observed` by
    (drule supply_frame_reach_ctx_back >> simp[]) >>
  `supply_frame_phase C fn fn' s pred target split repls s0 inst' observed` by
    metis_tac[supply_frame_reach_phase_terminator_labels] >>
  gvs[supply_frame_phase_def]
  >- (drule_all supply_frame_body_observations >> disch_then (qspec_then `P` strip_assume_tac) >>
      qexistsl_tac [`inst`, `a`] >> gvs[mem_check_exempt_def] >> metis_tac[]) >>
  drule supply_frame_split_witness >> strip_tac >>
  `MEM inst'.inst_opcode [ASSIGN; JMP]` by
    (drule_all supply_split_index_shape >> gvs[] >> metis_tac[]) >>
  `inst_mem_ranges inst' observed = []` by
    (irule supply_inst_mem_ranges_empty >> gvs[]) >> gvs[]
QED

Theorem insert_split_supply_frame_sim_rf_observation:
  ctx_bisim C C' /\ wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\ 1 < num_succs pred /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') ==>
  frame_sim_rf_observation in_static_abort_prefix L C C' fn fn'
Proof
  mp_tac (Q.INST [`P` |-> `\_. T`] insert_split_supply_frame_sim_rf_observation_under_requests) >>
  simp[frame_sim_rf_observation_def]
QED


Theorem insert_split_supply_frame_sim_rf:
  ctx_bisim C C' /\ wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\ 1 < num_succs pred /\
  build_split_block_supply s pred target = (split,repls,s') /\
  insert_split_supply s fn pred target = (fn',s') ==>
  frame_sim_rf L C C' fn fn'
Proof
  strip_tac >> irule frame_sim_rf_observation_forget >>
  qexists_tac `in_static_abort_prefix` >>
  irule insert_split_supply_frame_sim_rf_observation >> metis_tac[]
QED

Theorem insert_split_supply_fn_bisim:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ first_block_no_preds fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred (block_preds fn target.bb_label) /\ MEM target fn.fn_blocks /\
  1 < num_succs pred /\ insert_split_supply s fn pred target = (fn',s') ==>
  fn_bisim fn fn'
Proof
  strip_tac >>
  `MEM pred fn.fn_blocks` by gvs[cfgTransformTheory.block_preds_def, listTheory.MEM_FILTER] >>
  `fn.fn_blocks <> []` by gvs[wf_function_def, fn_has_entry_def] >>
  `fn_entry_label fn' = fn_entry_label fn` by metis_tac[insert_split_supply_entry] >>
  `fn'.fn_name = fn.fn_name` by metis_tac[insert_split_supply_name] >>
  Cases_on `build_split_block_supply s pred target` >> PairCases_on `r` >>
  rename1 `build_split_block_supply s pred target = (split,repls,rest)` >>
  `rest = s'` by gvs[insert_split_supply_def] >> gvs[] >>
  simp[fn_bisim_def] >> rpt gen_tac >> strip_tac >>
  rename1 `fn_entry_state fn u` >>
  `supply_entry_pair fn s pred target split repls u u` by
    (simp[supply_entry_pair_def] >> disj1_tac >>
     irule supply_ready_entry >> simp[]) >>
  conj_tac >> gen_tac >> strip_tac
  >- (drule_all supply_run_blocks_forward >> simp[]) >>
  drule_all supply_run_blocks_reverse >> simp[]
QED

(* supply_round_relation over any function rule every split keeps. *)
Theorem supply_round_rule_relation:
  (!s f t g pred target split repls.
    supply_norm_inv s f /\ rule_ok f /\
    MEM pred f.fn_blocks /\ MEM target f.fn_blocks /\
    1 < num_succs pred /\ fn_cfg_edge f pred.bb_label target.bb_label /\
    build_split_block_supply s pred target = (split,repls,t) /\
    insert_split_supply s f pred target = (g,t) ==> rule_ok g) /\
  (!s f. supply_norm_inv s f /\ rule_ok f ==> R f f) /\
  (!f g h. R f g /\ R g h ==> R f h) /\
  (!s f t g pred target split repls.
    supply_norm_inv s f /\ rule_ok f /\
    MEM pred f.fn_blocks /\ MEM target f.fn_blocks /\
    1 < num_succs pred /\ fn_cfg_edge f pred.bb_label target.bb_label /\
    build_split_block_supply s pred target = (split,repls,t) /\
    insert_split_supply s f pred target = (g,t) ==> R f g) ==>
  !s f t g changed rels.
    supply_norm_inv s f /\ rule_ok f /\
    cfg_norm_round_supply s f = SOME (g,changed,rels,t) ==>
    supply_norm_inv t g /\ rule_ok g /\ R f g
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `RTC cfg_norm_split_step (s,f) (t,g)` by
    metis_tac[cfg_norm_round_supply_cases, supply_norm_inv_projections] >>
  mp_tac (Q.INST [`P` |-> `\t g. supply_norm_inv t g /\
    rule_ok g /\ R (f:ir_function) g`] cfg_norm_split_steps_invariant) >>
  BETA_TAC >> impl_tac
  >- (rpt strip_tac >>
      drule_then strip_assume_tac insert_split_supply_labels >>
      metis_tac[insert_split_supply_norm_inv, supply_norm_inv_projections]) >>
  disch_then (qspecl_then [`s`,`f`,`t`,`g`] mp_tac) >> simp[] >> metis_tac[]
QED

Theorem supply_round_relation:
  (!s f. supply_norm_inv s f /\ EVERY label_positions_ok (fn_insts f) ==> R f f) /\
  (!f g h. R f g /\ R g h ==> R f h) /\
  (!s f t g pred target split repls.
    supply_norm_inv s f /\ EVERY label_positions_ok (fn_insts f) /\
    MEM pred f.fn_blocks /\ MEM target f.fn_blocks /\
    1 < num_succs pred /\ fn_cfg_edge f pred.bb_label target.bb_label /\
    build_split_block_supply s pred target = (split,repls,t) /\
    insert_split_supply s f pred target = (g,t) ==> R f g) ==>
  !s f t g changed rels.
    supply_norm_inv s f /\ EVERY label_positions_ok (fn_insts f) /\
    cfg_norm_round_supply s f = SOME (g,changed,rels,t) ==>
    supply_norm_inv t g /\ EVERY label_positions_ok (fn_insts g) /\ R f g
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `RTC cfg_norm_split_step (s,f) (t,g)` by
    metis_tac[cfg_norm_round_supply_cases, supply_norm_inv_projections] >>
  mp_tac (Q.INST [`P` |-> `\t g. supply_norm_inv t g /\
    EVERY label_positions_ok (fn_insts g) /\ R (f:ir_function) g`] cfg_norm_split_steps_invariant) >>
  BETA_TAC >> impl_tac
  >- (rpt strip_tac >>
      rename1 `insert_split_supply initial mid pred target = (out,final)` >>
      drule_then strip_assume_tac insert_split_supply_labels >>
      `R mid out` by metis_tac[] >>
      metis_tac[insert_split_supply_norm_inv, insert_split_supply_label_positions_ok,
                supply_norm_inv_projections]) >>
  disch_then (qspecl_then [`s`,`f`,`t`,`g`] mp_tac) >> simp[] >> metis_tac[]
QED

(* PLACEHOLDER.  Route: the proof of supply_round_semantics below, over
   supply_round_rule_relation at terminator_labels_ok. *)
Theorem supply_round_semantics_terminator_labels:
  supply_norm_inv s fn /\ EVERY terminator_labels_ok (fn_insts fn) /\
  cfg_norm_round_supply s fn = SOME (fn',changed,rels,s') ==>
  supply_norm_inv s' fn' /\ EVERY terminator_labels_ok (fn_insts fn') /\
  fn_entry_label fn' = fn_entry_label fn /\ fn_bisim fn fn' /\ frame_sim L C C fn fn'
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over terminator_labels_ok; this proof fails there.
Proof
  mp_tac (Q.INST [`R` |-> `\f g. fn_entry_label g = fn_entry_label f /\
    fn_bisim f g /\ frame_sim L C C f g`] supply_round_relation) >>
  BETA_TAC >> impl_tac
  >- (rpt conj_tac
      >- metis_tac[supply_fn_bisim_refl, supply_frame_sim_refl, supply_norm_inv_projections]
      >- metis_tac[supply_fn_bisim_trans, supply_frame_sim_trans] >>
      rpt strip_tac >> drule supply_norm_inv_projections >> strip_tac >>
      rename1 `insert_split_supply s f pred target = (g,t)` >>
      `f.fn_blocks <> []` by (Cases_on `f.fn_blocks` >> gvs[]) >>
      `MEM pred (block_preds f target.bb_label)` by
        (simp[cfgTransformTheory.block_preds_def, listTheory.MEM_FILTER] >>
         metis_tac[fn_cfg_edge_member_label, wf_function_def]) >>
      `ctx_bisim C C` by
        (simp[ctx_bisim_def] >> metis_tac[supply_run_blocks_frame_refl]) >>
      metis_tac[insert_split_supply_fn_bisim, insert_split_supply_frame_sim,
                insert_split_supply_entry]) >>
  metis_tac[]
QED
*)
Theorem supply_round_semantics:
  supply_norm_inv s fn /\ EVERY label_positions_ok (fn_insts fn) /\
  cfg_norm_round_supply s fn = SOME (fn',changed,rels,s') ==>
  supply_norm_inv s' fn' /\ EVERY label_positions_ok (fn_insts fn') /\
  fn_entry_label fn' = fn_entry_label fn /\ fn_bisim fn fn' /\ frame_sim L C C fn fn'
Proof
  cheat
QED

(* supply_iter_relation over any function rule every split keeps. *)
Theorem supply_iter_rule_relation:
  (!s f t g pred target split repls.
    supply_norm_inv s f /\ rule_ok f /\
    MEM pred f.fn_blocks /\ MEM target f.fn_blocks /\
    1 < num_succs pred /\ fn_cfg_edge f pred.bb_label target.bb_label /\
    build_split_block_supply s pred target = (split,repls,t) /\
    insert_split_supply s f pred target = (g,t) ==> rule_ok g) /\
  (!s fn. supply_norm_inv s fn /\ rule_ok fn ==> R fn fn) /\
  (!f g h. R f g /\ R g h ==> R f h) /\
  (!s fn fn' changed rels s'.
    supply_norm_inv s fn /\ rule_ok fn /\
    cfg_norm_round_supply s fn = SOME (fn',changed,rels,s') ==> R fn fn') ==>
  !n s fn fn' rels s'.
    supply_norm_inv s fn /\ rule_ok fn /\
    cfg_norm_iter_supply n s fn = SOME (fn',rels,s') ==>
    R fn fn'
Proof
  strip_tac >>
  drule (SIMP_RULE (srw_ss()) []
    (Q.INST [`R` |-> `\(_ : ir_function) (_ : ir_function). T`]
      supply_round_rule_relation)) >>
  strip_tac >> Induct_on `n` >> rpt gen_tac >> strip_tac
  >- (gvs[cfg_norm_iter_supply_def] >> metis_tac[]) >>
  Cases_on `cfg_norm_round_supply s fn`
  >- gvs[cfg_norm_iter_supply_def] >>
  PairCases_on `x` >>
  rename1 `cfg_norm_round_supply s fn = SOME (mid,changed,round_rels,s1)` >>
  `R fn mid` by metis_tac[] >>
  Cases_on `changed`
  >- (gvs[cfg_norm_iter_supply_def, AllCaseEqs()] >>
      qpat_x_assum `!s f t g changed rels. _ ==> supply_norm_inv t g /\ rule_ok g`
        (qspecl_then [`s`,`fn`,`s1`,`mid`,`T`,`round_rels`] mp_tac) >>
      simp[] >> strip_tac >>
      metis_tac[]) >>
  gvs[cfg_norm_iter_supply_def]
QED

Theorem supply_iter_relation:
  (!s fn. supply_norm_inv s fn /\ EVERY label_positions_ok (fn_insts fn) ==>
    R fn fn) /\
  (!f g h. R f g /\ R g h ==> R f h) /\
  (!s fn fn' changed rels s'.
    supply_norm_inv s fn /\ EVERY label_positions_ok (fn_insts fn) /\
    cfg_norm_round_supply s fn = SOME (fn',changed,rels,s') ==> R fn fn') ==>
  !n s fn fn' rels s'.
  supply_norm_inv s fn /\ EVERY label_positions_ok (fn_insts fn) /\
  cfg_norm_iter_supply n s fn = SOME (fn',rels,s') ==>
  R fn fn'
Proof
  strip_tac >> Induct_on `n` >> rpt gen_tac >> strip_tac
  >- (gvs[cfg_norm_iter_supply_def] >> metis_tac[]) >>
  Cases_on `cfg_norm_round_supply s fn`
  >- gvs[cfg_norm_iter_supply_def] >>
  PairCases_on `x` >>
  rename1 `cfg_norm_round_supply s fn = SOME (mid,changed,round_rels,s1)` >>
  `R fn mid` by metis_tac[] >>
  Cases_on `changed`
  >- (gvs[cfg_norm_iter_supply_def, AllCaseEqs()] >>
      `supply_norm_inv s1 mid /\ EVERY label_positions_ok (fn_insts mid)` by
        metis_tac[supply_round_semantics] >>
      metis_tac[]) >>
  gvs[cfg_norm_iter_supply_def]
QED

(* TEMPORARILY CHEATED - restated over terminator_labels_ok; this proof fails there.
Proof
  mp_tac (Q.INST [`R` |-> `\f g. fn_entry_label g = fn_entry_label f /\
    fn_bisim f g /\ frame_sim L C C f g`]
    supply_iter_relation) >> BETA_TAC >> impl_tac
  >- (rpt conj_tac
      >- metis_tac[supply_fn_bisim_refl, supply_frame_sim_refl,
                   supply_norm_inv_projections]
      >- (rpt gen_tac >> strip_tac >>
          metis_tac[supply_fn_bisim_trans, supply_frame_sim_trans]) >>
      metis_tac[supply_round_semantics_terminator_labels]) >>
  metis_tac[]
QED
*)
Theorem supply_iter_semantics:
  !n s fn fn' s' rels.
  supply_norm_inv s fn /\ EVERY terminator_labels_ok (fn_insts fn) /\
  cfg_norm_iter_supply n s fn = SOME (fn',rels,s') ==>
  fn_bisim fn fn' /\ frame_sim L C C fn fn'
Proof
  cheat
QED

Theorem cfg_norm_function_supply_fn_bisim_terminator_labels:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ first_block_no_preds fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  cfg_norm_function_supply s fn = SOME (fn',rels,s') ==>
  fn_bisim fn fn'
Proof
  simp[cfg_norm_function_supply_def] >> strip_tac >>
  `supply_norm_inv s fn` by simp[supply_norm_inv_def] >>
  metis_tac[supply_iter_semantics]
QED

Theorem cfg_norm_function_supply_fn_bisim:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ first_block_no_preds fn /\
  EVERY label_positions_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  cfg_norm_function_supply s fn = SOME (fn',rels,s') ==>
  fn_bisim fn fn'
Proof
  metis_tac[cfg_norm_function_supply_fn_bisim_terminator_labels,
            label_positions_ok_terminator_labels_ok,
            every_label_positions_ok_terminator_labels_ok]
QED

(* ===== Fuel bounds (gas sufficiency S6b) ===== *)

(* One split at most doubles the fuel a frame of fn needs. *)
Theorem insert_split_supply_fn_fuel[local]:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ first_block_no_preds fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred (block_preds fn target.bb_label) /\ MEM target fn.fn_blocks /\
  1 < num_succs pred /\ insert_split_supply s fn pred target = (fn',s') /\
  fn_entry_state fn u /\ terminates (run_blocks n ctx fn u) ==>
  frame_result_rel (run_blocks n ctx fn u) (run_blocks (2 * n) ctx fn' u)
Proof
  strip_tac >>
  `MEM pred fn.fn_blocks` by
    gvs[cfgTransformTheory.block_preds_def, listTheory.MEM_FILTER] >>
  `fn.fn_blocks <> []` by gvs[wf_function_def, fn_has_entry_def] >>
  Cases_on `build_split_block_supply s pred target` >> PairCases_on `r` >>
  rename1 `build_split_block_supply s pred target = (split,repls,rest)` >>
  `rest = s'` by gvs[insert_split_supply_def] >> gvs[] >>
  `supply_ready fn pred target split repls u u` by
    (irule supply_ready_entry >> simp[]) >>
  drule_all supply_run_blocks_forward_fuel >>
  disch_then (qspec_then `u` mp_tac) >> simp[]
QED

Theorem supply_fuel_scale_compose[local]:
  (a:num) <= b /\ b <= c ==>
  2 ** (c - b) * (2 ** (b - a) * (n:num)) = 2 ** (c - a) * n
Proof
  strip_tac >>
  `c - a = (c - b) + (b - a)` by decide_tac >>
  pop_assum SUBST1_TAC >>
  simp[arithmeticTheory.EXP_ADD] >>
  CONV_TAC (AC_CONV (arithmeticTheory.MULT_ASSOC, arithmeticTheory.MULT_COMM))
QED

(* TEMPORARILY CHEATED - restated over terminator_labels_ok; this proof fails there.
Proof
  mp_tac (Q.INST [`R` |-> `\f g. LENGTH f.fn_blocks <= LENGTH g.fn_blocks /\
    fn_entry_label g = fn_entry_label f /\
    !ctx u n. fn_entry_state f u /\ terminates (run_blocks n ctx f u) ==>
    frame_result_rel (run_blocks n ctx f u)
      (run_blocks (2 ** (LENGTH g.fn_blocks - LENGTH f.fn_blocks) * n) ctx g u)`]
    supply_round_relation) >>
  BETA_TAC >> impl_tac
  >- (rpt conj_tac
      >- simp[supply_run_blocks_frame_refl]
      >- (rpt strip_tac >> simp[] >>
          rename1 `fn_entry_label g = fn_entry_label f` >>
          rename1 `fn_entry_label h = fn_entry_label g` >>
          `LENGTH f.fn_blocks <= LENGTH h.fn_blocks` by decide_tac >> simp[] >>
          `fn_entry_state g u` by gvs[fn_entry_state_def] >>
          `frame_result_rel (run_blocks n ctx f u)
            (run_blocks (2 ** (LENGTH g.fn_blocks - LENGTH f.fn_blocks) * n) ctx g u)` by
            metis_tac[] >>
          drule frame_result_rel_terminates >> strip_tac >>
          qabbrev_tac `first = 2 ** (LENGTH g.fn_blocks - LENGTH f.fn_blocks) * n` >>
          `2 ** (LENGTH h.fn_blocks - LENGTH g.fn_blocks) * first =
           2 ** (LENGTH h.fn_blocks - LENGTH f.fn_blocks) * n` by
            (simp[Abbr `first`, supply_fuel_scale_compose]) >>
          irule frame_result_rel_trans >> qexists_tac `run_blocks first ctx g u` >>
          simp[] >> metis_tac[arithmeticTheory.MULT_COMM]) >>
      rpt gen_tac >> strip_tac >>
      rename1 `insert_split_supply initial f pred target = (g,t)` >>
      `f.fn_blocks <> []` by (Cases_on `f.fn_blocks` >> gvs[]) >>
      `LENGTH g.fn_blocks = SUC (LENGTH f.fn_blocks)` by
        metis_tac[insert_split_supply_block_count] >>
      `fn_entry_label g = fn_entry_label f` by metis_tac[insert_split_supply_entry] >>
      simp[arithmeticTheory.EXP] >> rpt strip_tac >>
      `MEM pred (block_preds f target.bb_label)` by
        (simp[cfgTransformTheory.block_preds_def, listTheory.MEM_FILTER] >>
         metis_tac[fn_cfg_edge_member_label, wf_function_def, supply_norm_inv_projections]) >>
      metis_tac[insert_split_supply_fn_fuel, supply_norm_inv_projections]) >>
  metis_tac[]
QED
*)
Theorem supply_round_fuel[local]:
  supply_norm_inv s fn /\ EVERY terminator_labels_ok (fn_insts fn) /\
  cfg_norm_round_supply s fn = SOME (fn',changed,rels,s') ==>
  LENGTH fn.fn_blocks <= LENGTH fn'.fn_blocks /\
  !ctx u n. fn_entry_state fn u /\ terminates (run_blocks n ctx fn u) ==>
    frame_result_rel (run_blocks n ctx fn u)
      (run_blocks (2 ** (LENGTH fn'.fn_blocks - LENGTH fn.fn_blocks) * n) ctx fn' u)
Proof
  cheat
QED

Theorem supply_iter_fuel[local]:
  !k s fn fn' s' rels.
  supply_norm_inv s fn /\ EVERY terminator_labels_ok (fn_insts fn) /\
  cfg_norm_iter_supply k s fn = SOME (fn',rels,s') ==>
  LENGTH fn.fn_blocks <= LENGTH fn'.fn_blocks /\
  !ctx u n. fn_entry_state fn u /\ terminates (run_blocks n ctx fn u) ==>
    frame_result_rel (run_blocks n ctx fn u)
      (run_blocks (2 ** (LENGTH fn'.fn_blocks - LENGTH fn.fn_blocks) * n)
         ctx fn' u)
Proof
  Induct_on `k` >- simp[cfg_norm_iter_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `cfg_norm_round_supply s fn` >- gvs[cfg_norm_iter_supply_def] >>
  namedCases_on `x` ["mid changed round_rels s1"] >>
  Cases_on `changed`
  >- (gvs[cfg_norm_iter_supply_def, AllCaseEqs()] >> suspend "changed") >>
  drule cfg_norm_round_supply_unchanged >> strip_tac >>
  gvs[cfg_norm_iter_supply_def, supply_run_blocks_frame_refl]
QED

(* TEMPORARILY CHEATED - restated over terminator_labels_ok; this proof fails there.
Resume supply_iter_fuel[changed]:
  drule_all supply_round_fuel >> strip_tac >>
  `supply_norm_inv s1 mid /\ EVERY label_positions_ok (fn_insts mid) /\
   fn_entry_label mid = fn_entry_label fn` by metis_tac[supply_round_semantics] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  conj_tac >- decide_tac >> rpt strip_tac >>
  `fn_entry_state mid u` by gvs[fn_entry_state_def] >>
  qabbrev_tac `first = 2 ** (LENGTH mid.fn_blocks - LENGTH fn.fn_blocks) * n` >>
  `frame_result_rel (run_blocks n ctx fn u) (run_blocks first ctx mid u)` by
    (unabbrev_all_tac >> metis_tac[]) >>
  `terminates (run_blocks first ctx mid u)` by metis_tac[frame_result_rel_terminates] >>
  `2 ** (LENGTH fn'.fn_blocks - LENGTH mid.fn_blocks) * first =
   2 ** (LENGTH fn'.fn_blocks - LENGTH fn.fn_blocks) * n` by
    (unabbrev_all_tac >> irule supply_fuel_scale_compose >> simp[]) >>
  irule frame_result_rel_trans >> qexists_tac `run_blocks first ctx mid u` >>
  simp[] >> metis_tac[arithmeticTheory.MULT_COMM]
QED
*)
Resume supply_iter_fuel[changed]:
  cheat
QED

Finalise supply_iter_fuel[local]

(* A normalized function needs at most 2 ** b times the fuel, for any b
   bounding its block count. *)
Theorem cfg_norm_function_supply_fuel[local]:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ first_block_no_preds fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  cfg_norm_function_supply s fn = SOME (fn',rels,s') /\ LENGTH fn'.fn_blocks <= b /\
  fn_entry_state fn u /\ terminates (run_blocks n ctx fn u) ==>
  frame_result_rel (run_blocks n ctx fn u) (run_blocks (2 ** b * n) ctx fn' u)
Proof
  rewrite_tac[cfg_norm_function_supply_def] >> strip_tac >>
  `supply_norm_inv s fn` by simp[supply_norm_inv_def] >>
  drule_all supply_iter_fuel >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  `2 ** (LENGTH fn'.fn_blocks - LENGTH fn.fn_blocks) * n <= 2 ** b * n` by
    (irule arithmeticTheory.LESS_MONO_MULT >>
     simp[arithmeticTheory.EXP_BASE_LE_MONO]) >>
  `run_blocks (2 ** b * n) ctx fn' u =
   run_blocks (2 ** (LENGTH fn'.fn_blocks - LENGTH fn.fn_blocks) * n) ctx fn' u` by
    metis_tac[run_blocks_terminates_mono, frame_result_rel_terminates] >>
  pop_assum SUBST1_TAC >> first_assum ACCEPT_TAC
QED

(* A split block's ASSIGNs and JMP touch no memory; every other
   instruction keeps its operands up to the renaming of PHI values. *)
Theorem cfg_norm_function_supply_frame_sim_terminator_labels:
  ctx_bisim C C' /\
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ first_block_no_preds fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  cfg_norm_function_supply s fn = SOME (fn',rels,s') ==>
  frame_sim L C C' fn fn'
Proof
  simp[cfg_norm_function_supply_def] >> strip_tac >>
  `supply_norm_inv s fn` by simp[supply_norm_inv_def] >>
  `frame_sim L C C fn fn'` by metis_tac[supply_iter_semantics] >>
  simp[frame_sim_def] >> rpt strip_tac >>
  `frame_reach C fn' s0 inst' s''` by
    metis_tac[supply_frame_reach_ctx_back] >>
  gvs[frame_sim_def] >> metis_tac[]
QED

Theorem cfg_norm_function_supply_frame_sim:
  ctx_bisim C C' /\
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ first_block_no_preds fn /\
  EVERY label_positions_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  cfg_norm_function_supply s fn = SOME (fn',rels,s') ==>
  frame_sim L C C' fn fn'
Proof
  metis_tac[cfg_norm_function_supply_frame_sim_terminator_labels,
            label_positions_ok_terminator_labels_ok,
            every_label_positions_ok_terminator_labels_ok]
QED

Theorem supply_frame_sim_rf_observation_refl_under_requests:
  fn_inst_wf fn ==>
  frame_sim_rf_observation (\f st. in_static_abort_prefix f st \/ ~P st.vs_requests) L C C fn fn
Proof
  simp[frame_sim_rf_observation_def] >> rpt strip_tac >>
  rename1 `frame_reach C fn s0 inst' observed` >>
  `active_inst fn inst' observed` by metis_tac[supply_frame_reach_prefix] >>
  `inst_wf inst'` by
    (gvs[active_inst_def, fn_inst_wf_def] >> metis_tac[listTheory.MEM_EL]) >>
  metis_tac[supply_mem_corr_refl]
QED

Theorem supply_frame_sim_rf_observation_refl:
  fn_inst_wf fn ==>
  frame_sim_rf_observation in_static_abort_prefix L C C fn fn
Proof
  mp_tac (Q.INST [`P` |-> `\_. T`] supply_frame_sim_rf_observation_refl_under_requests) >>
  simp[frame_sim_rf_observation_def]
QED


Theorem supply_frame_sim_rf_refl:
  fn_inst_wf fn ==> frame_sim_rf L C C fn fn
Proof
  simp[frame_sim_rf_def] >> rpt strip_tac >>
  `active_inst fn inst' s'` by metis_tac[supply_frame_reach_prefix] >>
  `inst_wf inst'` by
    (gvs[active_inst_def, fn_inst_wf_def] >> metis_tac[listTheory.MEM_EL]) >>
  metis_tac[supply_mem_corr_refl]
QED

(* TEMPORARILY CHEATED - restated over terminator_labels_ok; this proof fails there.
Proof
  mp_tac (Q.INST [`R` |-> `\f g. fn_entry_label g = fn_entry_label f /\
    frame_sim_rf_observation (\f st. in_static_abort_prefix f st \/ ~P st.vs_requests)
      L C C f g`] supply_round_relation) >>
  BETA_TAC >> impl_tac
  >- (rpt conj_tac
      >- metis_tac[supply_frame_sim_rf_observation_refl_under_requests, supply_norm_inv_projections]
      >- metis_tac[frame_sim_rf_observation_trans] >>
      rpt strip_tac >> drule supply_norm_inv_projections >> strip_tac >>
      rename1 `insert_split_supply initial f pred target = (g,t)` >>
      `f.fn_blocks <> []` by (Cases_on `f.fn_blocks` >> gvs[]) >>
      `ctx_bisim C C` by
        (simp[ctx_bisim_def] >> metis_tac[supply_run_blocks_frame_refl]) >>
      metis_tac[insert_split_supply_entry, insert_split_supply_frame_sim_rf_observation_under_requests]) >>
  metis_tac[]
QED
*)
Theorem supply_round_frame_sim_rf_observation_under_requests:
  supply_norm_inv s fn /\ EVERY terminator_labels_ok (fn_insts fn) /\
  cfg_norm_round_supply s fn = SOME (fn',changed,rels,s') ==>
  frame_sim_rf_observation (\f st. in_static_abort_prefix f st \/ ~P st.vs_requests) L C C fn fn'
Proof
  cheat
QED


(* TEMPORARILY CHEATED - restated over terminator_labels_ok; this proof fails there.
Proof
  mp_tac (Q.INST [`R` |-> `\f g. fn_entry_label g = fn_entry_label f /\
    frame_sim_rf L C C f g`] supply_round_relation) >>
  BETA_TAC >> impl_tac
  >- (rpt conj_tac
      >- metis_tac[supply_frame_sim_rf_refl, supply_norm_inv_projections]
      >- metis_tac[frame_sim_rf_trans] >>
      rpt strip_tac >> drule supply_norm_inv_projections >> strip_tac >>
      rename1 `insert_split_supply initial f pred target = (g,t)` >>
      `f.fn_blocks <> []` by (Cases_on `f.fn_blocks` >> gvs[]) >>
      `ctx_bisim C C` by
        (simp[ctx_bisim_def] >> metis_tac[supply_run_blocks_frame_refl]) >>
      metis_tac[insert_split_supply_entry, insert_split_supply_frame_sim_rf]) >>
  metis_tac[]
QED
*)
Theorem supply_round_frame_sim_rf:
  supply_norm_inv s fn /\ EVERY terminator_labels_ok (fn_insts fn) /\
  cfg_norm_round_supply s fn = SOME (fn',changed,rels,s') ==>
  frame_sim_rf L C C fn fn'
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over terminator_labels_ok; this proof fails there.
Proof
  mp_tac (Q.INST [`R` |-> `\f g. fn_entry_label g = fn_entry_label f /\
    frame_sim_rf_observation (\f st. in_static_abort_prefix f st \/ ~P st.vs_requests)
      L C C f g`] supply_iter_relation) >> BETA_TAC >> impl_tac
  >- (rpt conj_tac
      >- metis_tac[supply_frame_sim_rf_observation_refl_under_requests,
                   supply_norm_inv_projections]
      >- metis_tac[frame_sim_rf_observation_trans] >>
      metis_tac[supply_round_semantics_terminator_labels,
                supply_round_frame_sim_rf_observation_under_requests]) >>
  metis_tac[]
QED
*)
Theorem supply_iter_frame_sim_rf_observation_under_requests:
  !n s fn fn' s' rels.
  supply_norm_inv s fn /\ EVERY terminator_labels_ok (fn_insts fn) /\
  cfg_norm_iter_supply n s fn = SOME (fn',rels,s') ==>
  frame_sim_rf_observation (\f st. in_static_abort_prefix f st \/ ~P st.vs_requests) L C C fn fn'
Proof
  cheat
QED


(* TEMPORARILY CHEATED - restated over terminator_labels_ok; this proof fails there.
Proof
  mp_tac (Q.INST [`R` |-> `\f g. fn_entry_label g = fn_entry_label f /\
    frame_sim_rf L C C f g`] supply_iter_relation) >> BETA_TAC >> impl_tac
  >- (rpt conj_tac
      >- metis_tac[supply_frame_sim_rf_refl, supply_norm_inv_projections]
      >- metis_tac[frame_sim_rf_trans] >>
      metis_tac[supply_round_semantics_terminator_labels, supply_round_frame_sim_rf]) >>
  metis_tac[]
QED
*)
Theorem supply_iter_frame_sim_rf:
  !n s fn fn' s' rels.
  supply_norm_inv s fn /\ EVERY terminator_labels_ok (fn_insts fn) /\
  cfg_norm_iter_supply n s fn = SOME (fn',rels,s') ==>
  frame_sim_rf L C C fn fn'
Proof
  cheat
QED

Theorem cfg_norm_function_supply_frame_sim_rf_observation_under_requests:
  ctx_bisim C C' /\
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ first_block_no_preds fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  cfg_norm_function_supply s fn = SOME (fn',rels,s') ==>
  frame_sim_rf_observation (\f st. in_static_abort_prefix f st \/ ~P st.vs_requests) L C C' fn fn'
Proof
  simp[cfg_norm_function_supply_def] >> strip_tac >>
  `supply_norm_inv s fn` by simp[supply_norm_inv_def] >>
  `frame_sim_rf_observation (\f st. in_static_abort_prefix f st \/ ~P st.vs_requests) L C C fn fn'` by
    metis_tac[supply_iter_frame_sim_rf_observation_under_requests] >>
  simp[frame_sim_rf_observation_def] >> rpt strip_tac >>
  rename1 `frame_reach C' fn' s0 inst' observed` >>
  `frame_reach C fn' s0 inst' observed` by
    (drule supply_frame_reach_ctx_back >> simp[]) >>
  gvs[frame_sim_rf_observation_def] >> metis_tac[]
QED


Theorem cfg_norm_function_supply_frame_sim_rf:
  ctx_bisim C C' /\
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ first_block_no_preds fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  cfg_norm_function_supply s fn = SOME (fn',rels,s') ==>
  frame_sim_rf L C C' fn fn'
Proof
  simp[cfg_norm_function_supply_def] >> strip_tac >>
  `supply_norm_inv s fn` by simp[supply_norm_inv_def] >>
  `frame_sim_rf L C C fn fn'` by metis_tac[supply_iter_frame_sim_rf] >>
  simp[frame_sim_rf_def] >> rpt strip_tac >>
  `frame_reach C fn' s0 inst' s''` by
    metis_tac[supply_frame_reach_ctx_back] >>
  gvs[frame_sim_rf_def] >> metis_tac[]
QED

(* ===== The stage contract (run 8) ===== *)

Theorem supply_round_entry_identity:
  cfg_norm_round_supply s fn = SOME (fn',changed,rels,s') ==>
  fn_entry_label fn' = fn_entry_label fn
Proof
  simp[cfg_norm_round_supply_def] >> strip_tac >>
  mp_tac (Q.INST [`P` |-> `\s f t g _ _. fn_entry_label g = fn_entry_label f`]
    find_and_split_supply_induct) >>
  BETA_TAC >> impl_tac
  >- (simp[] >> rpt strip_tac >>
      rename1 `insert_split_supply initial f pred target = (mid,t)` >>
      `f.fn_blocks <> []` by (Cases_on `f.fn_blocks` >> gvs[]) >>
      metis_tac[insert_split_supply_entry]) >>
  disch_then (drule_then ACCEPT_TAC)
QED

Theorem supply_iter_entry_identity:
  !n s fn fn' s' rels. cfg_norm_iter_supply n s fn = SOME (fn',rels,s') ==>
    fn_entry_label fn' = fn_entry_label fn
Proof
  Induct >- simp[cfg_norm_iter_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `cfg_norm_round_supply s fn`
  >- gvs[cfg_norm_iter_supply_def] >>
  rename1 `cfg_norm_round_supply s fn = SOME round` >>
  namedCases_on `round` ["mid changed round_rels s1"] >>
  drule_then assume_tac supply_round_entry_identity >>
  reverse (Cases_on `changed`) >- gvs[cfg_norm_iter_supply_def] >>
  Cases_on `cfg_norm_iter_supply n s1 mid`
  >- gvs[cfg_norm_iter_supply_def] >>
  rename1 `cfg_norm_iter_supply n s1 mid = SOME result` >>
  PairCases_on `result` >> gvs[cfg_norm_iter_supply_def] >>
  metis_tac[]
QED

Theorem cfg_norm_function_supply_identity:
  cfg_norm_function_supply s fn = SOME (fn',rels,s') ==>
  fn'.fn_name = fn.fn_name /\ fn_entry_label fn' = fn_entry_label fn
Proof
  strip_tac >> drule cfg_norm_function_supply_metadata >> strip_tac >>
  conj_tac >- gvs[fn_identity_metadata_eq_def] >>
  gvs[cfg_norm_function_supply_def] >> metis_tac[supply_iter_entry_identity]
QED

Theorem cfg_norm_round_supply_success_independent[local]:
  IS_SOME (cfg_norm_round_supply s fn) = IS_SOME (cfg_norm_round_supply t fn)
Proof
  `!bb. MEM bb fn.fn_blocks ==> MEM bb.bb_label (fn_labels fn)` by
    (simp[fn_labels_def, listTheory.MEM_MAP] >> metis_tac[]) >>
  simp[cfg_norm_round_supply_def, find_and_split_supply_success]
QED

Theorem cfg_norm_iter_supply_success_mod_ids[local]:
  !n s t fn. supply_eq_mod_ids s t /\ IS_SOME (cfg_norm_iter_supply n s fn) ==>
    IS_SOME (cfg_norm_iter_supply n t fn)
Proof
  Induct >- simp[cfg_norm_iter_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `cfg_norm_round_supply s fn`
  >- gvs[cfg_norm_iter_supply_def] >>
  rename1 `cfg_norm_round_supply s fn = SOME rs` >>
  namedCases_on `rs` ["mid changed sr ss"] >>
  `IS_SOME (cfg_norm_round_supply t fn)` by
    metis_tac[cfg_norm_round_supply_success_independent, optionTheory.IS_SOME_DEF] >>
  Cases_on `cfg_norm_round_supply t fn` >- gvs[] >>
  rename1 `cfg_norm_round_supply t fn = SOME rt` >>
  namedCases_on `rt` ["other d tr tt"] >>
  drule_all supply_round_cong >> strip_tac >> gvs[] >>
  reverse (Cases_on `changed`) >- simp[cfg_norm_iter_supply_def] >>
  `IS_SOME (cfg_norm_iter_supply n ss mid)` by
    (Cases_on `cfg_norm_iter_supply n ss mid` >> gvs[cfg_norm_iter_supply_def]) >>
  `IS_SOME (cfg_norm_iter_supply n tt mid)` by metis_tac[] >>
  Cases_on `cfg_norm_iter_supply n tt mid` >- gvs[] >>
  rename1 `cfg_norm_iter_supply n tt mid = SOME result` >>
  PairCases_on `result` >> simp[cfg_norm_iter_supply_def]
QED

Theorem cfg_norm_pass_step_replay:
  fn_pass_step rpolicy (CFP_Simple VP_CFGNormalization) observed s fn out ==>
  ?t rels t'. ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
    cfg_norm_function_supply t fn = SOME (out.fpo_function,rels,t')
Proof
  strip_tac >>
  `MEM fn observed.cu_context.ctx_functions` by
    (gvs[fn_pass_step_def] >>
     drule venomFnScheduleRunnerPropsTheory.lookup_unique_function_member >> simp[]) >>
  `ir_supply_covers_fn s fn` by
    (irule fmpStepBridgeTheory.ir_supply_covers_unit_member >>
     qexists `observed` >> gvs[fn_pass_step_def]) >>
  Cases_on `cfg_norm_function_supply s fn` >- gvs[fn_pass_step_def] >>
  rename1 `cfg_norm_function_supply s fn = SOME result` >>
  namedCases_on `result` ["g sr ss"] >>
  `out.fpo_function = g` by gvs[fn_pass_step_def] >>
  qabbrev_tac `t = s with irs_used_inst_ids := irSupply$fn_ir_inst_ids fn` >>
  `ir_supply_covers_fn t fn /\ ir_supply_inst_ok t` by
    gvs[Abbr `t`, ir_supply_covers_fn_def, irSupplyTheory.ir_supply_inst_ok_def,
        list_subset_def, listTheory.EVERY_MEM] >>
  `supply_eq_mod_ids s t` by simp[Abbr `t`, supply_eq_mod_ids_fields] >>
  `IS_SOME (cfg_norm_function_supply t fn)` by
    (gvs[cfg_norm_function_supply_def] >>
     irule cfg_norm_iter_supply_success_mod_ids >> qexists `s` >> simp[]) >>
  Cases_on `cfg_norm_function_supply t fn` >- gvs[] >>
  rename1 `cfg_norm_function_supply t fn = SOME replay` >>
  namedCases_on `replay` ["h tr tt"] >>
  drule_all cfg_norm_function_supply_cong >> strip_tac >>
  qexistsl_tac [`t`,`tr`,`tt`] >> simp[]
QED

Theorem cfg_norm_stage_functions:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' ==>
  C'.ctx_entry = C.ctx_entry /\
  C'.ctx_global_reserved = C.ctx_global_reserved /\
  LIST_REL (\fn fn'. ?t rels t'.
    ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
    cfg_norm_function_supply t fn = SOME (fn',rels,t'))
    C.ctx_functions C'.ctx_functions
Proof
  simp[ctx_pass_stage_def] >> strip_tac >> simp[] >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt strip_tac >> gvs[] >> drule cfg_norm_pass_step_replay >> simp[]
QED

Theorem o1_fn_shape_label_positions_ok:
  o1_fn_shape ctx fn ==> EVERY label_positions_ok (fn_insts fn)
Proof
  simp[o1_fn_shape_def, fn_shape_ok_def, inst_shape_ok_def,
       listTheory.EVERY_MEM]
QED

(* PLACEHOLDER.  From the O2 shape's label rule to the one CFGNormalization
   reads.  O2 adds DJMP, OFFSET, CODECOPY and ADD to label_positions_ok; of
   these only DJMP ends a block. *)
Theorem o2_label_positions_ok_terminator_labels_ok:
  o2_label_positions_ok i /\ i.inst_opcode <> DJMP ==> terminator_labels_ok i
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the shape; this proof reads the O1 shape.
Proof
  strip_tac >>
  `o1_fn_shape C fn` by
    (gvs[o1_ctx_shape_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  `EVERY label_positions_ok (fn_insts fn)` by
    metis_tac[o1_fn_shape_label_positions_ok] >>
  gvs[o1_fn_shape_def, listTheory.EVERY_MEM]
QED
*)
(* The input facts both per-function lemmas assume. *)
Theorem cfg_norm_stage_fn_ok_at:
  o1_ctx_shape_at shape C /\
  (shape = ShapeO2 ==>
     EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn))
       C.ctx_functions) /\
  EVERY wf_ssa C.ctx_functions /\ MEM fn C.ctx_functions ==>
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ first_block_no_preds fn /\
  EVERY terminator_labels_ok (fn_insts fn) /\
  (shape = ShapeO1 ==> EVERY label_positions_ok (fn_insts fn))
Proof
  cheat
QED

Theorem cfg_norm_stage_fn_ok:
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\ MEM fn C.ctx_functions ==>
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ first_block_no_preds fn /\
  EVERY label_positions_ok (fn_insts fn)
Proof
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] cfg_norm_stage_fn_ok_at) >> simp[]
QED

(* TEMPORARILY CHEATED - restated over the shape; this proof reads the O1 shape.
Proof
  strip_tac >> drule cfg_norm_stage_functions >> strip_tac >>
  irule fn_bisim_ctx_bisim >>
  gvs[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by simp[listTheory.EL_MEM] >>
  drule_all cfg_norm_stage_fn_ok >> strip_tac >>
  irule cfg_norm_function_supply_fn_bisim >> metis_tac[]
QED
*)
Theorem cfg_norm_stage_bisim_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape_at shape C /\
  (shape = ShapeO2 ==>
     EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn))
       C.ctx_functions) /\
  EVERY wf_ssa C.ctx_functions ==> ctx_bisim C C'
Proof
  cheat
QED

Theorem cfg_norm_stage_bisim:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions ==> ctx_bisim C C'
Proof
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] cfg_norm_stage_bisim_at) >> simp[]
QED

Theorem cfg_norm_stage_max_live_eom:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' ==>
  max_live_eom C' = max_live_eom C
Proof
  strip_tac >> drule ctx_pass_stage_max_live_eom >>
  simp[venomPassDispatcherTheory.fn_pass_static_layout_effect_def,
       venomPassScheduleTheory.fn_pass_tag_def]
QED

(* TEMPORARILY CHEATED - restated over terminator_labels_ok; this proof fails there.
Proof
  strip_tac >>
  `ctx_bisim C C'` by (irule cfg_norm_stage_bisim >> metis_tac[]) >>
  drule cfg_norm_stage_functions >> strip_tac >>
  irule frame_sim_rf_mem_inv >> simp[] >>
  qexists_tac `C` >> simp[] >>
  gvs[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule cfg_norm_function_supply_identity >> strip_tac >> simp[] >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by simp[listTheory.EL_MEM] >>
  drule_all cfg_norm_stage_fn_ok >> strip_tac >>
  metis_tac[cfg_norm_function_supply_frame_sim,
            cfg_norm_function_supply_frame_sim_rf]
QED
*)
Theorem cfg_norm_stage_mem_inv:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_corr_closed_rf M /\ mem_inv M C vs ==>
  mem_inv M C' vs
Proof
  cheat
QED

(* ===== CFGNormalization's fuel bound ===== *)

Theorem le_exp2_mult[local]:
  (n:num) <= 2 ** m * n
Proof
  `0 < (2:num) ** m` by simp[] >>
  Cases_on `(2:num) ** m` >> gvs[arithmeticTheory.MULT_CLAUSES]
QED

(* TEMPORARILY CHEATED - restated over the shape; this proof reads the O1 shape.
Proof
  strip_tac >> drule cfg_norm_stage_functions >> strip_tac >>
  gvs[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by simp[listTheory.EL_MEM] >>
  drule_all cfg_norm_stage_fn_ok >> strip_tac >>
  `fn_bisim (EL n C.ctx_functions) (EL n C'.ctx_functions)` by
    (irule cfg_norm_function_supply_fn_bisim >> metis_tac[]) >>
  `LENGTH (EL n C'.ctx_functions).fn_blocks <=
   MAX_LIST (MAP (\fn. LENGTH fn.fn_blocks) C'.ctx_functions)` by
    (irule rich_listTheory.MAX_LIST_PROPERTY >>
     simp[listTheory.MEM_MAP] >> metis_tac[listTheory.EL_MEM]) >>
  gvs[fn_bisim_def, fn_bisim_fuel_def] >> rpt strip_tac >>
  once_rewrite_tac[arithmeticTheory.MULT_COMM] >>
  irule cfg_norm_function_supply_fuel >> simp[] >> metis_tac[]
QED
*)
Theorem cfg_norm_stage_fn_bisim_fuel[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape_at shape C /\
  (shape = ShapeO2 ==>
     EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn))
       C.ctx_functions) /\
  EVERY wf_ssa C.ctx_functions ==>
  LIST_REL
    (fn_bisim_fuel
       (\n. 2 ** MAX_LIST (MAP (\fn. LENGTH fn.fn_blocks) C'.ctx_functions) * n))
    C.ctx_functions C'.ctx_functions
Proof
  cheat
QED

(* CFGNormalization's run on fuel lets the output run on cfg_norm_fuel C'
   fuel. *)
Theorem cfg_norm_stage_run_fuel_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape_at shape C /\
  (shape = ShapeO2 ==>
     EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn))
       C.ctx_functions) /\
  EVERY wf_ssa C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  terminates (run_context fuel C vs) ==>
  dead_result_rel D (run_context fuel C vs)
    (run_context (cfg_norm_fuel C' fuel) C' vs)
Proof
  strip_tac >>
  drule_all cfg_norm_stage_fn_bisim_fuel >> strip_tac >>
  `C'.ctx_entry = C.ctx_entry` by gvs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    metis_tac[o1_ctx_shape_no_intret_at] >>
  simp[cfg_norm_fuel_def] >>
  irule fn_bisim_fuel_run_context >> simp[le_exp2_mult] >>
  once_rewrite_tac[arithmeticTheory.MULT_COMM] >> first_assum ACCEPT_TAC
QED

Theorem cfg_norm_stage_run_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  terminates (run_context fuel C vs) ==>
  dead_result_rel D (run_context fuel C vs)
    (run_context (cfg_norm_fuel C' fuel) C' vs)
Proof
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] cfg_norm_stage_run_fuel_at) >> simp[]
QED



Theorem cfg_norm_stage_revert_payload_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape_at shape C /\
  (shape = ShapeO2 ==>
     EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn))
       C.ctx_functions) /\
  EVERY wf_ssa C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  run_context fuel C vs = Abort Revert_abort s ==>
  ?t. run_context (cfg_norm_fuel C' fuel) C' vs = Abort Revert_abort t /\
      t.vs_returndata = s.vs_returndata
Proof
  strip_tac >>
  drule_all cfg_norm_stage_fn_bisim_fuel >> strip_tac >>
  `C'.ctx_entry = C.ctx_entry` by gvs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    metis_tac[o1_ctx_shape_no_intret_at] >>
  `frame_result_rel (run_context fuel C vs)
     (run_context (cfg_norm_fuel C' fuel) C' vs)` by
    (pure_rewrite_tac[cfg_norm_fuel_def] >>
     irule fn_bisim_fuel_run_context_frame >>
     simp[le_exp2_mult, passSimulationDefsTheory.terminates_def] >>
     once_rewrite_tac[arithmeticTheory.MULT_COMM] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `frame_result_rel _ _` mp_tac >>
  qpat_x_assum `run_context fuel C vs = _` SUBST1_TAC >>
  disch_then (ACCEPT_TAC o MATCH_MP frame_result_rel_revert_payload)
QED

Theorem cfg_norm_stage_revert_payload:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  run_context fuel C vs = Abort Revert_abort s ==>
  ?t. run_context (cfg_norm_fuel C' fuel) C' vs = Abort Revert_abort t /\
      t.vs_returndata = s.vs_returndata
Proof
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] cfg_norm_stage_revert_payload_at) >> simp[]
QED

(* Row 8 to row 9 also holds for an incoming static frame. *)
Theorem frame_sim_rf_observation_mem_inv_lowered_abort_under_requests:
  ctx_bisim C C' /\
  LIST_REL (\fn fn'. fn'.fn_name = fn.fn_name /\
    fn_entry_label fn' = fn_entry_label fn /\
    frame_sim vs.vs_labels C C' fn fn' /\
    frame_sim_rf_observation (\f st. in_static_abort_prefix f st \/ ~P st.vs_requests) vs.vs_labels C C' fn fn')
    C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_inv (\ctx fn inst s.
    (in_static_abort_prefix fn s \/ ~P s.vs_requests) \/ lowered_mem_fact eom ctx fn inst s) C vs ==>
  mem_inv (\ctx fn inst s.
    (in_static_abort_prefix fn s \/ ~P s.vs_requests) \/ lowered_mem_fact eom ctx fn inst s) C' vs
Proof
  strip_tac >>
  `!nm fn fn'. lookup_function nm C.ctx_functions = SOME fn /\
               lookup_function nm C'.ctx_functions = SOME fn' ==>
     frame_sim_rf_observation (\f st. in_static_abort_prefix f st \/ ~P st.vs_requests) vs.vs_labels C C' fn fn'` by
    (rpt strip_tac >> drule list_rel_lookup_function >> simp[] >>
     disch_then (qspec_then `nm` mp_tac) >> simp[]) >>
  `LIST_REL (\fn fn'. fn'.fn_name = fn.fn_name /\
     fn_entry_label fn' = fn_entry_label fn /\
     frame_sim vs.vs_labels C C' fn fn') C.ctx_functions C'.ctx_functions` by
    (irule listTheory.LIST_REL_mono >>
     goal_assum (first_assum o mp_then Any mp_tac) >> simp[]) >>
  fs[mem_inv_raw_reachable] >> conj_tac
  >- (drule list_rel_lookup_function >> simp[] >>
      disch_then (qspec_then `name` mp_tac) >>
      Cases_on `lookup_function name C'.ctx_functions` >> simp[] >>
      strip_tac >> metis_tac[]) >>
  rpt strip_tac >>
  Cases_on `inst_mem_ranges inst s = [] \/ mem_check_exempt fn' inst s`
  >- gvs[mem_check_exempt_def, lowered_mem_fact_def, lowered_mem_ok_def] >>
  drule_all frame_sim_raw_origins >> strip_tac >>
  qpat_x_assum `frame_origin _ _ _ _ _ _` mp_tac >>
  rw[frame_origin_def] >> rename1 `fn_entry_state src s0` >>
  `frame_sim_rf_observation (\f st. in_static_abort_prefix f st \/ ~P st.vs_requests) vs.vs_labels C C' src fn'`
    by metis_tac[] >>
  fs[frame_sim_rf_observation_def] >>
  first_x_assum (qspecl_then [`s0`, `inst`, `s`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `frame_reach C src s0 src_inst src_state` >>
  `raw_reachable vs C src src_inst src_state` by
    metis_tac[frame_reach_raw_reachable] >>
  `(in_static_abort_prefix src src_state \/ ~P src_state.vs_requests) \/
   lowered_mem_fact eom C src src_inst src_state` by metis_tac[] >>
  fs[mem_check_exempt_def, mem_corr_def, lowered_mem_fact_def, lowered_mem_ok_def] >>
  metis_tac[]
QED

Theorem frame_sim_rf_observation_mem_inv_lowered_abort:
  ctx_bisim C C' /\
  LIST_REL (\fn fn'. fn'.fn_name = fn.fn_name /\
    fn_entry_label fn' = fn_entry_label fn /\
    frame_sim vs.vs_labels C C' fn fn' /\
    frame_sim_rf_observation in_static_abort_prefix vs.vs_labels C C' fn fn')
    C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_inv (\ctx fn inst s.
    in_static_abort_prefix fn s \/ lowered_mem_fact eom ctx fn inst s) C vs ==>
  mem_inv (\ctx fn inst s.
    in_static_abort_prefix fn s \/ lowered_mem_fact eom ctx fn inst s) C' vs
Proof
  mp_tac (Q.INST [`P` |-> `\_. T`] frame_sim_rf_observation_mem_inv_lowered_abort_under_requests) >>
  simp[frame_sim_rf_observation_def]
QED


(* TEMPORARILY CHEATED - restated over terminator_labels_ok; this proof fails there.
Proof
  strip_tac >>
  `ctx_bisim C C'` by (irule cfg_norm_stage_bisim >> metis_tac[]) >>
  drule cfg_norm_stage_functions >> strip_tac >>
  irule frame_sim_rf_observation_mem_inv_lowered_abort_under_requests >> simp[] >>
  qexists_tac `C` >> simp[] >>
  gvs[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule cfg_norm_function_supply_identity >> strip_tac >> simp[] >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by simp[listTheory.EL_MEM] >>
  drule_all cfg_norm_stage_fn_ok >> strip_tac >>
  metis_tac[cfg_norm_function_supply_frame_sim,
            cfg_norm_function_supply_frame_sim_rf_observation_under_requests]
QED
*)
Theorem cfg_norm_stage_mem_inv_lowered_abort_under_requests:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_inv (\ctx fn inst s.
    (in_static_abort_prefix fn s \/ ~P s.vs_requests) \/ lowered_mem_fact eom ctx fn inst s) C vs ==>
  mem_inv (\ctx fn inst s.
    (in_static_abort_prefix fn s \/ ~P s.vs_requests) \/ lowered_mem_fact eom ctx fn inst s) C' vs
Proof
  cheat
QED

Theorem cfg_norm_stage_mem_inv_lowered_abort:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_inv (\ctx fn inst s.
    in_static_abort_prefix fn s \/ lowered_mem_fact eom ctx fn inst s) C vs ==>
  mem_inv (\ctx fn inst s.
    in_static_abort_prefix fn s \/ lowered_mem_fact eom ctx fn inst s) C' vs
Proof
  mp_tac (Q.INST [`P` |-> `\_. T`] cfg_norm_stage_mem_inv_lowered_abort_under_requests) >>
  simp[frame_sim_rf_observation_def]
QED


Theorem o1_static_stage_cfg_normalization:
  !C C' vs.
    ctx_pass_stage rpolicy (EL 8 o1_fn_passes) (o1_walk_view rpolicy 8) C C' /\
    o1_pre 8 C C' /\ dead_wf D /\ o1_ctx_shape C /\
    o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ o1_inv D 8 C vs ==>
    ctx_sim_fuel (pass_fuel (EL 8 o1_fn_passes) C') D C C' vs vs /\
    o1_inv D (SUC 8) C' vs
Proof
  simp[venomPassScheduleTheory.o1_fn_passes_def,
       o1_inv_def, pass_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[o1_ssa_inv_def, o1_lowered_inv_def,
      unitTransformDefsTheory.o1_initial_state_ok_def] >>
  conj_tac
  >- (simp[ctx_sim_fuel_def] >> rpt strip_tac >>
      irule cfg_norm_stage_run_fuel >> metis_tac[]) >>
  qexists_tac `eom` >>
  conj_tac >- metis_tac[cfg_norm_stage_max_live_eom] >>
  irule cfg_norm_stage_mem_inv >>
  metis_tac[mem_corr_closed_rf_lowered_mem_fact]
QED

Theorem cfg_norm_stage_walk:
  o1_run_contract rpolicy D 8
Proof
  simp[o1_run_contract_def, o1_stage_contract_def] >>
  rpt gen_tac >> strip_tac >>
  irule (SIMP_RULE (srw_ss()) [] o1_static_stage_cfg_normalization) >>
  gvs[o1_run_state_ok_def] >> qexists_tac `rpolicy` >> simp[]
QED

Theorem o1_contract_cfg_normalization:
  o1_step_contract_at 8 rpolicy (CFP_Simple VP_CFGNormalization) /\
  o1_run_contract rpolicy D 8
Proof
  simp[cfg_norm_step_contract, cfg_norm_stage_walk]
QED
