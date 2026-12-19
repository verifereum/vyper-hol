Theory o2ScfgDjumpTransfer
Ancestors
  o2ScfgDjumpInvariantDefs o2ScfgDjumpWitnessSteps o2UnitShapeDefs
  simplifyCfgMergeExec simplifyCfgMergeSegment simplifyCfgBypassExec
  simplifyCfgControl simplifyCfgSimTools passSimulationProps simplifyCfgMergeRuns simplifyCfgStruct simplifyCfgBypassClosure simplifyCfgDefs cfgTransform contextCodegenRel
  unitShapeDefs unitLabelMapIdentity stackPlanTypes venomInst venomWf venomExecProps
  venomExecProofs contextCodegenRel venomExecSemantics venomState rich_list list

Triviality o2_single_successor_jmp:
  inst_wf i /\ o2_label_positions_ok i /\ i.inst_opcode <> DJMP /\
  REVERSE (nub (get_successors i)) = [l] ==>
  i.inst_opcode = JMP /\ i.inst_operands = [Label l]
Proof
  strip_tac >>
  `!x. MEM x (get_successors i) <=> x = l` by
    metis_tac[MEM_nub, MEM_REVERSE, MEM] >>
  Cases_on `i.inst_opcode` >>
  gvs[get_successors_def, is_terminator_def, o2_label_positions_ok_def] >>
  gvs[inst_wf_def, label_positions_ok_def, get_label_def,
      scfg_nonlabel_get_label, scfg_nonlabel_successors] >>
  metis_tac[]
QED

Theorem scfg_single_successor_transfer_o2:
  (LAST bb.bb_instructions).inst_opcode <> DJMP /\ fn_inst_wf f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block d f.fn_blocks = SOME bb /\ bb_succs bb = [l] ==>
  (LAST bb.bb_instructions).inst_opcode = JMP /\
  (LAST bb.bb_instructions).inst_operands = [Label l] /\
  step_inst k C (LAST bb.bb_instructions) s = OK (jump_to l s)
Proof
  strip_tac >>
  `bb.bb_instructions <> []` by (strip_tac >> fs[bb_succs_def]) >>
  `MEM (LAST bb.bb_instructions) (fn_insts f)` by
    metis_tac[lookup_block_member_label, fn_insts_MEM, LAST_MEM] >>
  `inst_wf (LAST bb.bb_instructions) /\
   o2_label_positions_ok (LAST bb.bb_instructions)` by
    (fs[fn_inst_wf_def, EVERY_MEM] >>
     metis_tac[lookup_block_member_label, LAST_MEM]) >>
  `REVERSE (nub (get_successors (LAST bb.bb_instructions))) = [l]` by
    (Cases_on `bb.bb_instructions` >> fs[bb_succs_def]) >>
  drule_all o2_single_successor_jmp >> strip_tac >> simp[] >>
  Cases_on `LAST bb.bb_instructions` >> gvs[step_inst_def, step_inst_base_def]
QED

Theorem scfg_djmp_singleton_opcode:
  scfg_djmp_inv local f /\ lookup_block d f.fn_blocks = SOME bb /\
  bb_succs bb = [l] ==> (LAST bb.bb_instructions).inst_opcode <> DJMP
Proof
  strip_tac >> strip_tac >>
  `bb.bb_instructions <> []` by (strip_tac >> fs[bb_succs_def]) >>
  `is_djmp_block f d bb` by simp[is_djmp_block_def] >>
  `2 <= LENGTH (bb_succs bb)` by metis_tac[scfg_djmp_inv_def] >>
  pop_assum mp_tac >> simp[]
QED

Theorem scfg_djmp_single_successor_transfer:
  scfg_djmp_inv local f /\ fn_inst_wf f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block d f.fn_blocks = SOME bb /\ bb_succs bb = [l] ==>
  (LAST bb.bb_instructions).inst_opcode = JMP /\
  (LAST bb.bb_instructions).inst_operands = [Label l] /\
  step_inst k C (LAST bb.bb_instructions) s = OK (jump_to l s)
Proof
  metis_tac[scfg_djmp_singleton_opcode, scfg_single_successor_transfer_o2]
QED

Theorem scfg_djmp_chain_splice_transfer:
  scfg_djmp_inv local f /\ fn_inst_wf f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_merge_blocks f a b /\ scfg_chain_splice a s t ==>
  step_inst k C (LAST a.bb_instructions) s = OK (jump_to b.bb_label s) /\
  enters_block f (jump_to b.bb_label s) (jump_to b.bb_label s) /\
  scfg_chain_segment a b (jump_to b.bb_label s) t
Proof
  strip_tac >>
  `bb_succs a = [b.bb_label] /\ no_phis b` by fs[can_merge_blocks_def] >>
  drule_all scfg_djmp_single_successor_transfer >> strip_tac >> simp[] >>
  conj_tac >-
    (fs[no_phis_def] >>
     simp[enters_block_def, jump_to_def, eval_phis_no_phis,
          no_phis_phi_prefix_length_zero]) >>
  metis_tac[scfg_chain_splice_segment]
QED

Triviality o2_two_successors_jnz:
  inst_wf i /\ o2_label_positions_ok i /\ i.inst_opcode <> DJMP /\
  LENGTH (nub (get_successors i)) = 2 ==>
  ?c l r. i.inst_opcode = JNZ /\ i.inst_operands = [c; Label l; Label r] /\
          ~is_label_operand c
Proof
  strip_tac >> Cases_on `i.inst_opcode` >>
  gvs[get_successors_def, is_terminator_def, o2_label_positions_ok_def] >>
  gvs[inst_wf_def, label_positions_ok_def, get_label_def] >>
  gvs[scfg_nonlabel_get_label, scfg_nonlabel_successors, nub_def]
QED

Theorem scfg_bypass_source_step_o2:
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ wf_function f /\ fn_inst_wf f /\
  fn_defs_reach_uses f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  fn_entry_state f s0 /\ frame_reach C f s0 (LAST a.bb_instructions) s ==>
  ?l. step_inst k C (LAST a.bb_instructions) s = OK (jump_to l s) /\
      step_inst k' C' (scfg_bypass_term b.bb_label (HD (bb_succs b))
        (LAST a.bb_instructions)) (scfg_ctrl cur prev n s) =
      OK (jump_to (if l = b.bb_label then HD (bb_succs b) else l)
            (scfg_ctrl cur prev n s))
Proof
  strip_tac >>
  `MEM a f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `LENGTH (bb_succs a) = 2` by fs[can_bypass_jump_def, num_succs_def] >>
  `a.bb_instructions <> []` by (strip_tac >> fs[bb_succs_def]) >>
  `MEM (LAST a.bb_instructions) a.bb_instructions` by metis_tac[LAST_MEM] >>
  `inst_wf (LAST a.bb_instructions)` by (fs[fn_inst_wf_def] >> metis_tac[]) >>
  `o2_label_positions_ok (LAST a.bb_instructions)` by
    (fs[EVERY_MEM] >> metis_tac[fn_insts_MEM]) >>
  `LENGTH (nub (get_successors (LAST a.bb_instructions))) = 2` by
    (Cases_on `a.bb_instructions` >> gvs[bb_succs_def]) >>
  drule_all o2_two_successors_jnz >> strip_tac >>
  `(LAST a.bb_instructions).inst_opcode <> PHI /\
   MEM c (LAST a.bb_instructions).inst_operands` by simp[] >>
  drule_all scfg_frame_eval_nonlabel >> strip_tac >>
  Cases_on `eval_operand c s` >> gvs[] >>
  rename1 `eval_operand c s = SOME v` >>
  qexists_tac `if v = 0w then r else l` >> conj_tac
  >- (irule scfg_step_jnz >> simp[]) >>
  irule scfg_bypass_jnz_step >> simp[]
QED

Theorem scfg_djmp_bypass_source_step:
  scfg_djmp_inv local f /\ wf_function f /\ fn_inst_wf f /\
  fn_defs_reach_uses f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  fn_entry_state f s0 /\ frame_reach C f s0 (LAST a.bb_instructions) s ==>
  ?l. step_inst k C (LAST a.bb_instructions) s = OK (jump_to l s) /\
      step_inst k' C' (scfg_bypass_term b.bb_label (HD (bb_succs b))
        (LAST a.bb_instructions)) (scfg_ctrl cur prev n s) =
      OK (jump_to (if l = b.bb_label then HD (bb_succs b) else l)
            (scfg_ctrl cur prev n s))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM a f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `a.bb_instructions <> []` by
    (strip_tac >> fs[can_bypass_jump_def, num_succs_def, bb_succs_def]) >>
  `(LAST a.bb_instructions).inst_opcode <> DJMP` by
    metis_tac[bypass_source_not_djmp, is_djmp_block_def] >>
  metis_tac[scfg_bypass_source_step_o2]
QED

Theorem scfg_djmp_chain_branch_exit:
  wf_function f /\ fn_inst_wf f /\ can_merge_blocks f a b /\
  MEM a f.fn_blocks /\ scfg_chain_segment a b s t /\ active_inst f i s /\
  is_terminator i.inst_opcode /\ step_inst k C i s = OK u /\ ~u.vs_halted ==>
  ?v. step_inst k C i t = OK v /\ scfg_chain_exit a b u v
Proof
  strip_tac >>
  `a.bb_label <> b.bb_label` by metis_tac[can_merge_blocks_distinct] >>
  `s.vs_current_bb <> a.bb_label` by
    (strip_tac >>
     `s.vs_inst_idx < LENGTH (FRONT a.bb_instructions)` by
       fs[scfg_chain_segment_def] >>
     `a.bb_instructions <> []` by metis_tac[wf_function_def, bb_well_formed_def] >>
     `s.vs_inst_idx < LENGTH a.bb_instructions - 1` by fs[LENGTH_FRONT] >>
     fs[active_inst_def] >>
     `bb = a` by metis_tac[same_label_same_block] >> gvs[] >>
     metis_tac[wf_non_terminator_prefix]) >>
  `inst_wf i` by metis_tac[active_inst_wf] >>
  `i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
  `step_inst_base i s = OK u` by fs[Once step_inst_def] >>
  `MEM u.vs_current_bb (get_successors i)` by
    metis_tac[venomExecPropsTheory.step_inst_base_term_succs] >>
  drule_all scfg_active_terminator_last >> strip_tac >>
  `MEM u.vs_current_bb (bb_succs bb)` by
    (Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, MEM_nub]) >>
  `u.vs_current_bb <> b.bb_label` by
    (strip_tac >> gvs[] >> metis_tac[can_merge_blocks_unique_pred]) >>
  drule_all scfg_terminator_jump >> strip_tac >>
  `step_inst k C i s = OK (jump_to u.vs_current_bb s)` by metis_tac[] >>
  drule_all scfg_chain_segment_branch >> strip_tac >>
  qexists_tac `jump_to u.vs_current_bb t` >> metis_tac[]
QED
