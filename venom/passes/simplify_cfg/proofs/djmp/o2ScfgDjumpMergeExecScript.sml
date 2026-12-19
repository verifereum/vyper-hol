Theory o2ScfgDjumpMergeExec
Ancestors
  o2ScfgDjumpTransfer o2ScfgDjumpMergeEntry simplifyCfgMergeRuns
  simplifyCfgFragments passSimulationProps
  simplifyCfgMergeSegment simplifyCfgMergePaths simplifyCfgMergeExec
  simplifyCfgSimTools simplifyCfgControl simplifyCfgControlExec simplifyCfgDefs o2ScfgDjumpInvariantDefs
  o2UnitShapeDefs cfgTransform contextCodegenRel passSimulationDefs
  venomWf venomInst venomState venomExecSemantics venomExecProofs
  list rich_list

Overload chain_run_source[local] = ``\N C a b bb s r.
  (exec_block N C bb s = r /\ (bb.bb_label <> a.bb_label \/ (!u. r <> OK u))) \/
  (?x. bb.bb_label = a.bb_label /\ exec_block N C bb s = OK x /\
       ~x.vs_halted /\ x.vs_current_bb = b.bb_label /\ run_block N C b x = r)``

Triviality chain_segment_instruction:
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  a.bb_label <> b.bb_label /\ b.bb_instructions <> [] /\
  scfg_chain_segment a b s t /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt ==>
  get_instruction bt t.vs_inst_idx =
    OPTION_MAP (scfg_phi_image a b bt.bb_label) (get_instruction bb s.vs_inst_idx)
Proof
  strip_tac >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_member_label] >>
  fs[scfg_chain_segment_def]
  >- (`bb = a` by metis_tac[optionTheory.SOME_11] >>
      `bt = scfg_chain_block a b a` by
        metis_tac[scfg_djmp_chain_lookup, optionTheory.SOME_11, optionTheory.OPTION_MAP_DEF] >>
      gvs[] >>
      `t.vs_inst_idx < LENGTH a.bb_instructions` by
        (Cases_on `a.bb_instructions` >> gvs[LENGTH_FRONT]) >>
      simp[scfg_chain_instruction_left, get_instruction_def])
  >- (`bb = b` by metis_tac[optionTheory.SOME_11] >>
      `bt = scfg_chain_block a b a` by
        metis_tac[scfg_djmp_chain_lookup, optionTheory.SOME_11, optionTheory.OPTION_MAP_DEF] >>
      gvs[] >> Cases_on `s.vs_inst_idx < LENGTH b.bb_instructions`
      >- simp[scfg_chain_instruction_right, get_instruction_def] >>
      simp[scfg_chain_block_def, get_instruction_def]) >>
  `bt = scfg_chain_block a b bb` by
    metis_tac[scfg_djmp_chain_lookup, optionTheory.SOME_11, optionTheory.OPTION_MAP_DEF] >>
  gvs[] >> Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions` >>
  simp[scfg_chain_block_def, get_instruction_def, EL_MAP]
QED

Triviality chain_source_splice:
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  a.bb_instructions <> [] /\ (LAST a.bb_instructions).inst_opcode = JMP /\
  step_inst N C (LAST a.bb_instructions) s = OK (jump_to b.bb_label s) /\
  no_phis b /\ scfg_chain_splice a s t /\ ~s.vs_halted /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  chain_run_source N C a b bb s r ==>
  scfg_chain_segment a b (jump_to b.bb_label s) t /\
  lookup_block (jump_to b.bb_label s).vs_current_bb f.fn_blocks = SOME b /\
  ~(jump_to b.bb_label s).vs_halted /\ exec_block N C b (jump_to b.bb_label s) = r
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_current_bb = a.bb_label /\
   s.vs_inst_idx = LENGTH (FRONT a.bb_instructions)` by fs[scfg_chain_splice_def] >>
  `bb = a` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bb = a` SUBST_ALL_TAC >>
  `get_instruction a s.vs_inst_idx = SOME (LAST a.bb_instructions)` by
    (Cases_on `a.bb_instructions` >> gvs[get_instruction_def, LENGTH_FRONT, LAST_EL]) >>
  `is_terminator (LAST a.bb_instructions).inst_opcode` by simp[is_terminator_def] >>
  `~(jump_to b.bb_label s).vs_halted` by simp[jump_to_def] >>
  `exec_block N C a s = OK (jump_to b.bb_label s)` by
    (CONV_TAC (LAND_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> PHI) b.bb_instructions` by fs[no_phis_def] >>
  `run_block N C b (jump_to b.bb_label s) = exec_block N C b (jump_to b.bb_label s)` by
    simp[run_block_def, no_phis_def, eval_phis_no_phis,
         no_phis_phi_prefix_length_zero, jump_to_def] >>
  `scfg_chain_segment a b (jump_to b.bb_label s) t` by
    metis_tac[scfg_chain_splice_segment] >>
  simp[jump_to_def] >>
  qpat_x_assum `chain_run_source N C a b a s r` mp_tac >>
  simp[] >> metis_tac[jump_to_def]
QED

Triviality chain_source_error:
  chain_run_source N C a b bb s r /\ exec_block N C bb s = Error e ==>
  r = Error e
Proof
  metis_tac[exec_result_distinct]
QED

Triviality chain_source_advance:
  get_instruction bb s.vs_inst_idx = SOME i /\
  ~is_terminator i.inst_opcode /\ step_inst N C i s = OK u /\
  chain_run_source N C a b bb s r ==>
  chain_run_source N C a b bb (u with vs_inst_idx := SUC s.vs_inst_idx) r
Proof
  strip_tac >>
  `exec_block N C bb s =
   exec_block N C bb (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (CONV_TAC (LAND_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
  metis_tac[]
QED

Theorem scfg_chain_exec_match_o2:
  wf_function f /\ fn_inst_wf f /\ (LAST a.bb_instructions).inst_opcode <> DJMP /\
  EVERY o2_label_positions_ok (fn_insts f) /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ ~s.vs_halted /\
  (scfg_chain_segment a b s t \/ scfg_chain_splice a s t) /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt /\
  chain_run_source N C a b bb s r ==>
  ?q. exec_block N C bt t = q /\ scfg_result r q /\
    (!u v. r = OK u /\ q = OK v ==> scfg_chain_exit a b u v)
Proof
  qid_spec_tac `r` >> qid_spec_tac `bb` >> qid_spec_tac `s` >>
  qid_spec_tac `t` >>
  measureInduct_on `LENGTH bt.bb_instructions - t.vs_inst_idx` >>
  rpt gen_tac >> disch_tac >> rename1 `idx = t.vs_inst_idx` >>
  rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `a.bb_instructions <> [] /\ b.bb_instructions <> []` by
    metis_tac[wf_function_def, bb_well_formed_def] >>
  `a.bb_label <> b.bb_label /\ bb_succs a = [b.bb_label] /\ no_phis b` by
    fs[can_merge_blocks_def] >>
  SUBGOAL_THEN (Term `?w bw. scfg_chain_segment a b w t /\ ~w.vs_halted /\
    lookup_block w.vs_current_bb f.fn_blocks = SOME bw /\
    chain_run_source N C a b bw w r`)
    (qx_choose_then `w` (qx_choose_then `bw` (map_every assume_tac o CONJUNCTS)))
  >-
    (qpat_x_assum `scfg_chain_segment a b s t \/ _` strip_assume_tac
     >- (qexistsl_tac [`s`, `bb`] >> simp[]) >>
     `(LAST a.bb_instructions).inst_opcode = JMP /\
      step_inst N C (LAST a.bb_instructions) s = OK (jump_to b.bb_label s)` by
       metis_tac[scfg_single_successor_transfer_o2] >>
     drule_all chain_source_splice >> strip_tac >>
     qexistsl_tac [`jump_to b.bb_label s`, `b`] >> simp[]) >>
  qpat_x_assum `scfg_chain_segment a b s t \/ _` kall_tac >>
  qpat_x_assum `lookup_block s.vs_current_bb _ = _` kall_tac >>
  qpat_x_assum `chain_run_source N C a b bb s r` kall_tac >>
  drule_all chain_segment_instruction >> disch_then assume_tac >>
  Cases_on `get_instruction bw w.vs_inst_idx`
  >- (`exec_block N C bw w = Error "block not terminated"` by
        simp[Once exec_block_def] >>
      `r = Error "block not terminated"` by metis_tac[chain_source_error] >>
      qexists_tac `r` >> simp[Once exec_block_def, scfg_result_def]) >>
  rename1 `get_instruction bw w.vs_inst_idx = SOME i` >>
  Cases_on `i.inst_opcode = PHI`
  >- (`exec_block N C bw w = Error "phi outside prefix"` by
        simp[Once exec_block_def, step_inst_phi_error] >>
      `r = Error "phi outside prefix"` by metis_tac[chain_source_error] >>
      qexists_tac `r` >>
      simp[Once exec_block_def, step_inst_phi_error, scfg_result_def]) >>
  `get_instruction bt t.vs_inst_idx = SOME i` by fs[scfg_phi_image_nonphi] >>
  qabbrev_tac `z = step_inst N C i w` >>
  `step_inst N C i w = z` by simp[Abbr `z`] >>
  Cases_on `?u. z = OK u`
  >- (pop_assum (qx_choose_then `u` SUBST_ALL_TAC) >> suspend "continue") >>
  `!u. z <> OK u` by metis_tac[] >>
  `exec_block N C bw w = z` by metis_tac[scfg_exec_terminal] >>
  `r = z` by metis_tac[] >>
  `scfg_result z (step_inst N C i t)` by
    metis_tac[scfg_chain_segment_payload, scfg_payload_step] >>
  `!u. step_inst N C i t <> OK u` by
    (qpat_x_assum `scfg_result z _` mp_tac >>
     qpat_x_assum `!u. z <> OK u` mp_tac >>
     rpt (pop_assum kall_tac) >>
     Cases_on `z` >> Cases_on `step_inst N C i t` >> simp[scfg_result_def]) >>
  qexists_tac `step_inst N C i t` >> simp[] >>
  metis_tac[scfg_exec_terminal]
QED

Resume scfg_chain_exec_match_o2[continue]:
  Cases_on `is_terminator i.inst_opcode`
  >- (`u = jump_to u.vs_current_bb w` by metis_tac[scfg_terminator_jump] >>
      `~u.vs_halted` by
        (qpat_x_assum `u = jump_to _ w` (fn th => once_rewrite_tac[th]) >>
         simp[jump_to_def]) >>
      `active_inst f i w` by
        (irule scfg_lookup_active >> qexistsl_tac [`w`, `bw`] >>
         metis_tac[lookup_block_member_label]) >>
      `bw.bb_label <> a.bb_label` by
        (strip_tac >>
         `bw = a` by metis_tac[same_label_same_block, lookup_block_member_label] >>
         gvs[] >>
         `w.vs_current_bb = a.bb_label` by metis_tac[lookup_block_member_label] >>
         `w.vs_inst_idx < LENGTH (FRONT a.bb_instructions)` by
           (qpat_x_assum `scfg_chain_segment a b w t` mp_tac >>
            simp[scfg_chain_segment_def]) >>
         `w.vs_inst_idx < LENGTH a.bb_instructions - 1` by (Cases_on `a.bb_instructions` >> gvs[LENGTH_FRONT]) >>
         fs[get_instruction_def] >> metis_tac[passSimulationPropsTheory.wf_non_terminator_prefix]) >>
      `exec_block N C bw w = OK u` by simp[Once exec_block_def] >>
      `r = OK u` by metis_tac[] >>
      drule_all scfg_djmp_chain_branch_exit >> strip_tac >>
      `~v.vs_halted` by
        (qpat_x_assum `scfg_chain_exit a b u v` mp_tac >>
         simp[scfg_chain_exit_def, scfg_payload_def] >> strip_tac >>
         qpat_x_assum `v = scfg_ctrl _ _ _ u`
           (fn th => once_rewrite_tac[th]) >> simp[scfg_ctrl_def]) >>
      qexists_tac `OK v` >>
      simp[Once exec_block_def, scfg_result_def] >> fs[scfg_chain_exit_def]) >>
  drule_all chain_source_advance >> disch_then assume_tac >>
  drule_all scfg_chain_segment_advance >>
  disch_then (qx_choose_then `v` (map_every assume_tac o CONJUNCTS)) >>
  `u.vs_halted = w.vs_halted` by
    (qpat_assum `step_inst N C i w = OK u`
       (mp_then Any mp_tac venomInstPropsTheory.step_preserves_halted) >> simp[]) >>
  `u.vs_current_bb = w.vs_current_bb /\ v.vs_current_bb = t.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  `t.vs_inst_idx < LENGTH bt.bb_instructions` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  `?q. exec_block N C bt (v with vs_inst_idx := SUC t.vs_inst_idx) = q /\
       scfg_result r q /\
       (!u v. r = OK u /\ q = OK v ==> scfg_chain_exit a b u v)` by
    (first_x_assum irule >> simp[] >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  qexists_tac `q` >> simp[] >>
  CONV_TAC (LAND_CONV (REWR_CONV exec_block_def)) >> simp[]
QED
Finalise scfg_chain_exec_match_o2

Theorem scfg_djmp_chain_exec_match:
  wf_function f /\ fn_inst_wf f /\ scfg_djmp_inv local f /\
  EVERY o2_label_positions_ok (fn_insts f) /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ ~s.vs_halted /\
  (scfg_chain_segment a b s t \/ scfg_chain_splice a s t) /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt /\
  chain_run_source N C a b bb s r ==>
  ?q. exec_block N C bt t = q /\ scfg_result r q /\
    (!u v. r = OK u /\ q = OK v ==> scfg_chain_exit a b u v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `bb_succs a = [b.bb_label]` by fs[can_merge_blocks_def] >>
  `(LAST a.bb_instructions).inst_opcode <> DJMP` by
    metis_tac[scfg_djmp_singleton_opcode] >>
  irule scfg_chain_exec_match_o2 >> metis_tac[]
QED

Theorem scfg_djmp_chain_exec_forward_fuel:
  wf_function f /\ fn_inst_wf f /\ scfg_djmp_inv local f /\
  EVERY o2_label_positions_ok (fn_insts f) /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ ~s.vs_halted /\
  (scfg_chain_segment a b s t \/ scfg_chain_splice a s t) /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt /\
  chain_run_source N C a b bb s r /\ terminates r ==>
  ?q. exec_block N C bt t = q /\ scfg_result r q /\
    (!u v. r = OK u /\ q = OK v ==> scfg_chain_exit a b u v)
Proof
  strip_tac >> irule scfg_djmp_chain_exec_match >>
  metis_tac[]
QED
