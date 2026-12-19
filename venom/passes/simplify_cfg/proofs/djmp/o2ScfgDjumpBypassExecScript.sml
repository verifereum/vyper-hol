Theory o2ScfgDjumpBypassExec
Ancestors
  o2ScfgDjumpTransfer o2ScfgDjumpInvariantDefs o2ScfgDjumpWitnessSteps o2UnitShapeDefs
  simplifyCfgBypassRuns simplifyCfgBypassEntry simplifyCfgBypassExec
  simplifyCfgBypassPaths simplifyCfgBypassStatic simplifyCfgBypassClosure
  simplifyCfgBypassShape simplifyCfgDataflow simplifyCfgDefs simplifyCfgControl simplifyCfgControlExec
  simplifyCfgMergeRuns simplifyCfgAvailability simplifyCfgFragments
  simplifyCfgSimTools simplifyCfgMergeSegment o1PassLift contextCodegenRel instIdxIndep
  passSimulationDefs passSimulationProps cfgTransform
  venomInstProps venomInst venomWf venomWfProps venomExecProofs venomExecProps
  venomExecSemantics venomState list rich_list

Overload bypass_static[local] = ``\local f a b.
  wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\ scfg_djmp_inv local f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b``

Overload bypass_step_static[local] = ``\f a b.
  wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ (LAST b.bb_instructions).inst_opcode <> DJMP /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b``

Theorem scfg_djmp_bypass_opcodes:
  scfg_djmp_inv local f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b ==>
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ (LAST b.bb_instructions).inst_opcode <> DJMP
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM a f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `a.bb_instructions <> []` by
    (strip_tac >> fs[can_bypass_jump_def, num_succs_def, bb_succs_def]) >>
  `bb_succs b = [HD (bb_succs b)]` by
    (Cases_on `bb_succs b` >> gvs[can_bypass_jump_def, num_succs_def, LENGTH_EQ_NUM_compute]) >>
  metis_tac[bypass_source_not_djmp, is_djmp_block_def, scfg_djmp_singleton_opcode]
QED

Theorem scfg_bypass_singleton_run_o2:
  bypass_step_static f a b /\ ~s.vs_halted ==>
  run_block k C b s = OK (jump_to (HD (bb_succs b)) s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH b.bb_instructions = 1 /\ LENGTH (bb_succs b) = 1` by
    fs[can_bypass_jump_def, num_succs_def] >>
  `b.bb_instructions = [LAST b.bb_instructions] /\ bb_succs b = [HD (bb_succs b)]` by
    (Cases_on `b.bb_instructions` >> Cases_on `bb_succs b` >>
     gvs[LENGTH_EQ_NUM_compute]) >>
  drule_all scfg_single_successor_transfer_o2 >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) b.bb_instructions` by
    (qpat_assum `b.bb_instructions = [_]` (once_rewrite_tac o single) >> simp[]) >>
  `phi_prefix_length b.bb_instructions = 0` by
    metis_tac[no_phis_phi_prefix_length_zero] >>
  simp[run_block_def, eval_phis_no_phis] >>
  once_rewrite_tac[exec_block_def] >> simp[get_instruction_def] >>
  qpat_assum `b.bb_instructions = [_]` (once_rewrite_tac o single) >>
  simp[jump_to_def, is_terminator_def]
QED

Triviality bypass_nonsource_target:
  wf_function f /\ fn_inst_wf f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  can_bypass_jump f a b /\ active_inst f i s /\ is_terminator i.inst_opcode /\
  s.vs_current_bb <> a.bb_label /\ step_inst k C i s = OK u /\ ~u.vs_halted ==>
  u.vs_current_bb <> b.bb_label
Proof
  strip_tac >>
  `inst_wf i` by metis_tac[active_inst_wf] >>
  `i.inst_opcode <> INVOKE` by (Cases_on `i.inst_opcode` >> fs[is_terminator_def]) >>
  `step_inst_base i s = OK u` by fs[Once step_inst_def] >>
  `MEM u.vs_current_bb (get_successors i)` by metis_tac[step_inst_base_term_succs] >>
  drule_all scfg_active_terminator_last >> strip_tac >>
  `MEM u.vs_current_bb (bb_succs bb)` by
    (Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, MEM_nub]) >>
  `fn_cfg_edge f s.vs_current_bb u.vs_current_bb` by
    (simp[fn_cfg_edge_def] >> metis_tac[]) >>
  metis_tac[scfg_bypass_incoming]
QED

Triviality bypass_terminator_step:
  bypass_step_static f a b /\ fn_entry_state f s0 /\ frame_reach C f s0 i s /\
  is_terminator i.inst_opcode /\ scfg_bypass_aligned a b s t /\
  ~s.vs_halted ==>
  scfg_result (step_inst k C i s)
    (step_inst k C
      (scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) s.vs_current_bb i) t) /\
  (!u v. step_inst k C i s = OK u /\
      step_inst k C
        (scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) s.vs_current_bb i) t = OK v ==>
      scfg_bypass_aligned a b
        (if u.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) u else u) v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `active_inst f i s` by metis_tac[frame_reach_active] >>
  `i.inst_opcode <> PHI` by (Cases_on `i.inst_opcode` >> fs[is_terminator_def]) >>
  Cases_on `s.vs_current_bb = a.bb_label`
  >- suspend "source" >>
  `scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) s.vs_current_bb i = i` by
    simp[scfg_bypass_image_def, update_phi_bypass_def] >>
  simp[] >> conj_tac >- metis_tac[scfg_bypass_ordinary_result] >>
  rpt strip_tac >>
  `MEM i.inst_opcode [JMP; JNZ; DJMP] /\ u = jump_to u.vs_current_bb s` by
    metis_tac[scfg_terminator_jump] >>
  `~u.vs_halted` by
    (qpat_assum `u = jump_to _ _` (once_rewrite_tac o single) >> simp[jump_to_def]) >>
  `u.vs_current_bb <> b.bb_label` by metis_tac[bypass_nonsource_target] >> simp[] >>
  `u.vs_prev_bb = SOME s.vs_current_bb /\ u.vs_inst_idx = 0` by
    (qpat_x_assum `u = jump_to _ _` mp_tac >>
     simp[jump_to_def, venom_state_component_equality]) >>
  fs[scfg_bypass_aligned_def] >>
  qpat_x_assum `step_inst k C i t = OK v` mp_tac >>
  simp[scfg_ctrl_branch, exec_result_map_def] >>
  gvs[jump_to_def, scfg_ctrl_def]
QED

Resume bypass_terminator_step[source]:
  drule_all scfg_active_terminator_last >> strip_tac >>
  `MEM a f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `bb = a` by metis_tac[same_label_same_block] >>
  `bb_succs b = [HD (bb_succs b)]` by
    (Cases_on `bb_succs b` >> gvs[num_succs_def, can_bypass_jump_def, LENGTH_EQ_NUM_compute]) >>
  `a.bb_label <> b.bb_label /\ HD (bb_succs b) <> b.bb_label` by
    metis_tac[can_bypass_jump_labels_distinct, scfg_bypass_target_distinct] >>
  gvs[] >> drule_all scfg_bypass_source_step_o2 >>
  disch_then (qspec_then
    `OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb` mp_tac) >>
  disch_then (qspec_then `s.vs_inst_idx` mp_tac) >>
  disch_then (qspec_then `k` mp_tac) >>
  disch_then (qspec_then `k` mp_tac) >>
  disch_then (qspec_then `a.bb_label` mp_tac) >>
  disch_then (qspec_then `C` strip_assume_tac) >>
  `scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) s.vs_current_bb
      (LAST a.bb_instructions) =
    scfg_bypass_term b.bb_label (HD (bb_succs b)) (LAST a.bb_instructions)` by
    (simp[scfg_bypass_image_def, update_phi_bypass_def] >>
     metis_tac[scfg_bypass_term_opcode, is_terminator_def]) >>
  gvs[scfg_bypass_aligned_def] >>
  Cases_on `l = b.bb_label` >> gvs[scfg_result_def, scfg_payload_def, jump_to_def, scfg_ctrl_def]
QED

Finalise bypass_terminator_step[local]

Theorem scfg_bypass_exec_match_o2:
  bypass_step_static f a b /\ fn_entry_state f s0 /\
  MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\ ~s.vs_halted /\
  (!i. get_instruction bb s.vs_inst_idx = SOME i ==> frame_reach C f s0 i s) /\
  scfg_bypass_aligned a b s t /\ exec_block k C bb s = r ==>
  ?q. exec_block k C (scfg_bypass_block a b bb) t = q /\ scfg_result r q /\
    (!u v. r = OK u /\ q = OK v ==>
      scfg_bypass_aligned a b
        (if u.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) u else u) v)
Proof
  qid_spec_tac `r` >> qid_spec_tac `t` >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt gen_tac >> disch_tac >> rename1 `idx = s.vs_inst_idx` >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (`get_instruction (scfg_bypass_block a b bb) t.vs_inst_idx = NONE` by
        fs[scfg_bypass_instruction, scfg_bypass_aligned_def, scfg_ctrl_def] >>
      `r = Error "block not terminated"` by
        (qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >> simp[Once exec_block_def]) >>
      qexists_tac `r` >> simp[Once exec_block_def]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `frame_reach C f s0 i s` by metis_tac[] >>
  qabbrev_tac `j = scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) bb.bb_label i` >>
  `get_instruction (scfg_bypass_block a b bb) t.vs_inst_idx = SOME j` by
    fs[Abbr `j`, scfg_bypass_instruction, scfg_bypass_aligned_def, scfg_ctrl_def] >>
  `is_terminator j.inst_opcode = is_terminator i.inst_opcode` by
    (simp[Abbr `j`] >> metis_tac[scfg_bypass_image_opcode, is_terminator_def]) >>
  `scfg_result (step_inst k C i s) (step_inst k C j t)` by
    (Cases_on `is_terminator i.inst_opcode`
     >- (mp_tac (Q.INST [`s0` |-> `s0`, `f` |-> `f`]
           bypass_terminator_step) >> simp[Abbr `j`] >> metis_tac[]) >>
     Cases_on `i.inst_opcode = PHI`
     >- (`j.inst_opcode = PHI` by
           (simp[Abbr `j`] >> metis_tac[scfg_bypass_image_opcode]) >>
         simp[step_inst_non_invoke, step_inst_base_opcode_eqs]) >>
     simp[Abbr `j`, scfg_bypass_image_ordinary] >> metis_tac[scfg_bypass_ordinary_result]) >>
  Cases_on `?u. step_inst k C i s = OK u`
  >- (pop_assum (qx_choose_then `u` assume_tac) >> suspend "continue") >>
  `r = step_inst k C i s` by metis_tac[scfg_exec_terminal] >>
  `!v. step_inst k C j t <> OK v` by
    (qpat_x_assum `scfg_result (step_inst k C i s) _` mp_tac >>
     qpat_x_assum `~(?u. step_inst k C i s = OK u)` mp_tac >>
     Cases_on `step_inst k C i s` >> Cases_on `step_inst k C j t` >>
     simp[scfg_result_def]) >>
  qexists_tac `step_inst k C j t` >> simp[] >> metis_tac[scfg_exec_terminal]
QED

Resume scfg_bypass_exec_match_o2[continue]:
  Cases_on `is_terminator i.inst_opcode`
  >- suspend "branch" >>
  `i.inst_opcode <> PHI` by metis_tac[scfg_step_OK_nonphi] >>
  `j = i` by simp[Abbr `j`, scfg_bypass_image_ordinary] >>
  drule_all scfg_bypass_ordinary_advance >> strip_tac >>
  `u.vs_current_bb = s.vs_current_bb /\ u.vs_halted = s.vs_halted` by
    metis_tac[step_preserves_control_flow, step_preserves_halted] >>
  `!i'. get_instruction bb (SUC s.vs_inst_idx) = SOME i' ==>
    frame_reach C f s0 i' (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (rpt strip_tac >> irule (cj 2 frame_reach_rules) >> conj_tac
     >- (simp[active_inst_def] >> qexists_tac `bb` >> gvs[get_instruction_def]) >>
     qexistsl_tac [`k`, `i`] >> simp[]) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  `exec_block k C bb (u with vs_inst_idx := SUC s.vs_inst_idx) = r` by
    (qpat_x_assum `exec_block _ _ bb s = r` mp_tac >> simp[Once exec_block_def]) >>
  qabbrev_tac `target_next = scfg_ctrl s.vs_current_bb
      (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb)
      s.vs_inst_idx u` >>
  `?q. exec_block k C (scfg_bypass_block a b bb) (target_next with vs_inst_idx := SUC t.vs_inst_idx) = q /\
       scfg_result r q /\
       (!x y. r = OK x /\ q = OK y ==>
         scfg_bypass_aligned a b
           (if x.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) x else x) y)` by
     (first_x_assum (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
      (impl_tac >- decide_tac) >>
      disch_then (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
      simp[] >> disch_then (qspec_then
        `target_next with vs_inst_idx := SUC t.vs_inst_idx` mp_tac) >> simp[]) >>
  qexists_tac `q` >> simp[] >>
  CONV_TAC (LAND_CONV (REWR_CONV exec_block_def)) >> simp[]
QED

Resume scfg_bypass_exec_match_o2[branch]:
  `u = jump_to u.vs_current_bb s` by metis_tac[scfg_terminator_jump] >>
  `~u.vs_halted` by
    (qpat_assum `u = jump_to _ _` (once_rewrite_tac o single) >> simp[jump_to_def]) >>
  `r = OK u` by
    (qpat_x_assum `exec_block _ _ bb s = r` mp_tac >> simp[Once exec_block_def]) >>
  `?v. step_inst k C j t = OK v /\ scfg_payload u v` by
    (Cases_on `step_inst k C j t` >> fs[scfg_result_def]) >>
  `~v.vs_halted` by
    (qpat_x_assum `scfg_payload u v` mp_tac >> simp[scfg_payload_def] >>
     strip_tac >> qpat_assum `v = scfg_ctrl _ _ _ u` (once_rewrite_tac o single) >>
     simp[scfg_ctrl_def]) >>
  qexists_tac `OK v` >> simp[Once exec_block_def, scfg_result_def] >>
  mp_tac (Q.INST [`s0` |-> `s0`, `f` |-> `f`] bypass_terminator_step) >>
  simp[Abbr `j`] >> metis_tac[]
QED

Finalise scfg_bypass_exec_match_o2

Theorem scfg_djmp_bypass_singleton_run:
  bypass_static local f a b /\ ~s.vs_halted ==>
  run_block k C b s = OK (jump_to (HD (bb_succs b)) s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all scfg_djmp_bypass_opcodes >> strip_tac >>
  irule scfg_bypass_singleton_run_o2 >> simp[] >> metis_tac[]
QED

Theorem scfg_djmp_bypass_exec_match:
  bypass_static local f a b /\ fn_entry_state f s0 /\
  MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\ ~s.vs_halted /\
  (!i. get_instruction bb s.vs_inst_idx = SOME i ==> frame_reach C f s0 i s) /\
  scfg_bypass_aligned a b s t /\ exec_block k C bb s = r ==>
  ?q. exec_block k C (scfg_bypass_block a b bb) t = q /\ scfg_result r q /\
    (!u v. r = OK u /\ q = OK v ==>
      scfg_bypass_aligned a b
        (if u.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) u else u) v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all scfg_djmp_bypass_opcodes >> strip_tac >>
  irule scfg_bypass_exec_match_o2 >> simp[] >> metis_tac[]
QED

Theorem scfg_djmp_bypass_exec_forward_fuel:
  bypass_static local f a b /\ fn_entry_state f s0 /\
  MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\ ~s.vs_halted /\
  (!i. get_instruction bb s.vs_inst_idx = SOME i ==> frame_reach C f s0 i s) /\
  scfg_bypass_aligned a b s t /\ exec_block k C bb s = r /\ terminates r ==>
  ?q. exec_block k C (scfg_bypass_block a b bb) t = q /\ scfg_result r q /\
    (!u v. r = OK u /\ q = OK v ==>
      scfg_bypass_aligned a b
        (if u.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) u else u) v)
Proof
  strip_tac >> irule scfg_djmp_bypass_exec_match >> metis_tac[]
QED
