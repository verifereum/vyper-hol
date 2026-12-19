Theory o2ScfgDjumpMergeRun
Ancestors
  o2ScfgDjumpTransfer o2ScfgDjumpPhiFixups
  o2ScfgDjumpMergeExec o2ScfgDjumpMergeEntry simplifyCfgMergeGlobalRuns
  simplifyCfgMergeSemantics simplifyCfgMergeEntry simplifyCfgMergeStatic
  simplifyCfgMergePaths simplifyCfgMergeSegment simplifyCfgStruct
  simplifyCfgFragments simplifyCfgAvailability simplifyCfgFramePrefixes simplifyCfgControl
  simplifyCfgControlExec simplifyCfgDefs o2ScfgDjumpInvariantDefs o2UnitShapeDefs
  unitShapeDefs o1PassLift passSimulationDefs cfgTransform
  venomExecSemantics venomExecProofs venomExecProps venomWf venomWfProps
  venomInst venomState
  instIdxIndep list rich_list

Overload merge_input[local] = ``\local f a b.
  wf_function f /\ fn_inst_wf f /\ scfg_djmp_inv local f /\
  EVERY o2_label_positions_ok (fn_insts f) /\ simplify_cfg_fn_ok f /\
  first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  (!bb i l. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
            MEM (Label l) i.inst_operands ==> fn_cfg_edge f l bb.bb_label)``

Overload merge_step_input[local] = ``\f a b.
  wf_function f /\ fn_inst_wf f /\ (LAST a.bb_instructions).inst_opcode <> DJMP /\
  EVERY o2_label_positions_ok (fn_insts f) /\ simplify_cfg_fn_ok f /\
  first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  (!bb i l. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
            MEM (Label l) i.inst_operands ==> fn_cfg_edge f l bb.bb_label)``

Overload chain_block_source[local] = ``\N C a b bb s r.
  (run_block N C bb s = r /\ (bb.bb_label <> a.bb_label \/ (!u. r <> OK u))) \/
  (?x. bb.bb_label = a.bb_label /\ run_block N C bb s = OK x /\
      ~x.vs_halted /\ x.vs_current_bb = b.bb_label /\ run_block N C b x = r)``

Triviality chain_block_match:
  merge_step_input f a b /\ fn_entry_state f s0 /\
  scfg_bprefix C f s0 s /\ ~s.vs_halted /\ scfg_chain_exit a b s t /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  chain_block_source N C a b bb s r ==>
  ?bt q. lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt /\
    run_block N C bt t = q /\ scfg_result r q /\
    (!u v. r = OK u /\ q = OK v ==> scfg_chain_exit a b u v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ MEM bb f.fn_blocks /\
   bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_member_label] >>
  `a.bb_instructions <> [] /\ b.bb_instructions <> [] /\
   is_terminator (LAST a.bb_instructions).inst_opcode` by
    metis_tac[wf_function_def, bb_well_formed_def] >>
  `a.bb_label <> b.bb_label` by metis_tac[can_merge_blocks_distinct] >>
  `s.vs_current_bb <> b.bb_label /\ t.vs_current_bb = s.vs_current_bb` by
    (qpat_x_assum `scfg_chain_exit a b s t` mp_tac >> simp[scfg_chain_exit_def] >> metis_tac[]) >>
  `lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks =
    SOME (scfg_chain_block a b bb)` by
    simp[scfg_djmp_chain_lookup] >>
  `case s.vs_prev_bb of NONE => fn_entry_label f = SOME s.vs_current_bb
    | SOME p => fn_cfg_edge f p s.vs_current_bb` by
    (drule_all scfg_bprefix_incoming >> strip_tac
     >- gvs[fn_entry_state_def] >>
     simp[] >> metis_tac[]) >>
  `!i l. MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
          MEM (Label l) i.inst_operands ==> fn_cfg_edge f l bb.bb_label` by metis_tac[] >>
  drule_all scfg_djmp_chain_eval_phis >>
  disch_then (qspec_then `0` strip_assume_tac) >>
  `t = scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb) 0 s` by
    metis_tac[scfg_chain_exit_ctrl] >>
  qpat_x_assum `t = scfg_ctrl _ _ 0 s` (fn eq => assume_tac eq >>
    qpat_x_assum `eval_phis (scfg_ctrl _ _ 0 s) _ = _`
      (assume_tac o REWRITE_RULE [GSYM eq])) >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >- suspend "phis_ok" >>
  `run_block N C bb s = Error e` by simp[run_block_def] >>
  `r = Error e` by metis_tac[exec_result_distinct] >>
  qexistsl_tac [`scfg_chain_block a b bb`, `r`] >>
  simp[run_block_def, exec_result_map_def, scfg_result_def]
QED

Resume chain_block_match[phis_ok]:
  rename1 `eval_phis s bb.bb_instructions = OK s_phi` >>
  qabbrev_tac `j = phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `u = s_phi with vs_inst_idx := j` >>
  qabbrev_tac `v = scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb) j s_phi` >>
  `u.vs_current_bb = s.vs_current_bb /\ ~u.vs_halted` by
    (simp[Abbr `u`] >> metis_tac[eval_phis_preserves_current_bb, eval_phis_preserves_halted]) >>
  `v.vs_current_bb = t.vs_current_bb` by simp[Abbr `v`, scfg_ctrl_def] >>
  `run_block N C bb s = exec_block N C bb u` by simp[run_block_def, Abbr `u`] >>
  `run_block N C (scfg_chain_block a b bb) t =
    exec_block N C (scfg_chain_block a b bb) v` by
    simp[run_block_def, exec_result_map_def, Abbr `v`, scfg_ctrl_def] >>
  `scfg_payload u v /\ u.vs_inst_idx = j /\ v.vs_inst_idx = j` by
    (qunabbrev_tac `v` >> qunabbrev_tac `u` >>
     simp_tac (srw_ss()) [scfg_payload_def, scfg_ctrl_def]) >>
  `scfg_chain_segment a b u v \/ scfg_chain_splice a u v` by
    (Cases_on `s.vs_current_bb = a.bb_label`
     >- (`bb = a` by metis_tac[optionTheory.SOME_11] >>
         qpat_x_assum `bb = a` SUBST_ALL_TAC >>
         `(LAST a.bb_instructions).inst_opcode <> PHI` by (strip_tac >> fs[is_terminator_def]) >>
         `j <= LENGTH (FRONT a.bb_instructions)` by
           (mp_tac (Q.SPEC `a.bb_instructions`
              (Q.INST [`ys` |-> `[]:instruction list`] scfg_phi_splice)) >>
            simp[Abbr `j`] >> metis_tac[phi_prefix_length_le]) >>
         `j < LENGTH (FRONT a.bb_instructions) \/ j = LENGTH (FRONT a.bb_instructions)` by decide_tac >>
         qpat_x_assum `a.bb_label = s.vs_current_bb` kall_tac >>
         simp[scfg_chain_segment_def, scfg_chain_splice_def]) >>
     simp[scfg_chain_segment_def]) >>
  `?q. exec_block N C (scfg_chain_block a b bb) v = q /\ scfg_result r q /\
    (!x y. r = OK x /\ q = OK y ==> scfg_chain_exit a b x y)` by
    (irule scfg_chain_exec_match_o2 >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`bb`, `f`, `u`] >>
     simp[] >> metis_tac[]) >>
  qexistsl_tac [`scfg_chain_block a b bb`, `q`] >> simp[]
QED

Finalise chain_block_match[local]

Triviality chain_run_a_next:
  wf_function f /\ fn_inst_wf f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ can_merge_blocks f a b /\ run_block n C a s = OK u ==>
  ~u.vs_halted /\ u.vs_current_bb = b.bb_label
Proof
  strip_tac >> simp[] >> conj_tac
  >- metis_tac[venomExecPropsTheory.run_block_OK_not_halted] >>
  `wf_function f /\ fn_inst_wf f /\ MEM a f.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  `bb_well_formed a /\ EVERY inst_wf a.bb_instructions` by
    metis_tac[wf_function_bb_well_formed, fn_inst_wf_every_bb] >>
  `MEM u.vs_current_bb (bb_succs a)` by
    (irule venomExecPropsTheory.run_block_current_bb_in_succs >>
     conj_tac
     >- (gvs[bb_well_formed_def] >> rpt strip_tac >>
         `i < LENGTH a.bb_instructions` by decide_tac >>
         first_x_assum drule_all >> decide_tac) >>
     gvs[bb_well_formed_def] >> metis_tac[]) >>
  gvs[can_merge_blocks_def]
QED

Theorem chain_terminal_forward_fuel[local]:
  merge_step_input f a b /\ fn_entry_state f s0 /\
  scfg_bprefix C f s0 s /\ ~s.vs_halted /\ scfg_chain_exit a b s t /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  ((run_block N C bb s = r /\
       (bb.bb_label <> a.bb_label \/ (!u. r <> OK u))) \/
   (?x. bb.bb_label = a.bb_label /\
       run_block N C bb s = OK x /\ ~x.vs_halted /\
       x.vs_current_bb = b.bb_label /\ run_block N C b x = r)) /\
  terminates r /\ (!v. r <> OK v) ==>
  frame_result_rel r (run_blocks (SUC N) C (scfg_chain f a b) t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all chain_block_match >> strip_tac >>
  `terminates q /\ (!v. q <> OK v)` by
    (Cases_on `r` >> Cases_on `q` >> gvs[scfg_result_def, terminates_def]) >>
  `frame_result_rel r q` by metis_tac[scfg_result_terminal] >>
  `run_blocks (SUC N) C (scfg_chain f a b) t = q` by
    (Cases_on `q` >> gvs[run_blocks_unfold, terminates_def]) >> simp[]
QED

Theorem chain_continue_forward_fuel[local]:
  merge_step_input f a b /\ fn_entry_state f s0 /\
  scfg_bprefix C f s0 s /\ ~s.vs_halted /\ scfg_chain_exit a b s t /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  ((run_block N C bb s = OK u /\ bb.bb_label <> a.bb_label) \/
   (?x. bb.bb_label = a.bb_label /\
       run_block N C bb s = OK x /\ ~x.vs_halted /\
       x.vs_current_bb = b.bb_label /\ run_block N C b x = OK u)) /\
  (!w. scfg_chain_exit a b u w ==>
     frame_result_rel r (run_blocks N C (scfg_chain f a b) w)) ==>
  frame_result_rel r (run_blocks (SUC N) C (scfg_chain f a b) t)
Proof
  strip_tac >>
  `?bt q. lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt /\
      run_block N C bt t = q /\ scfg_result (OK u) q /\
      (!u' v. OK u = OK u' /\ q = OK v ==> scfg_chain_exit a b u' v)` by
    (irule chain_block_match >> simp[terminates_def] >> metis_tac[]) >>
  `?w. q = OK w` by (Cases_on `q` >> fs[scfg_result_def]) >>
  qpat_x_assum `q = OK w` SUBST_ALL_TAC >>
  `scfg_chain_exit a b u w` by metis_tac[exec_result_11] >>
  `~w.vs_halted` by metis_tac[venomExecPropsTheory.run_block_OK_not_halted] >>
  simp[run_blocks_unfold]
QED

Theorem chain_runs_forward_fuel[local]:
  !n s r t. merge_step_input f a b /\ fn_entry_state f s0 /\
  scfg_bprefix C f s0 s /\ ~s.vs_halted /\ scfg_chain_exit a b s t /\
  run_blocks n C f s = r /\ terminates r ==>
  frame_result_rel r (run_blocks n C (scfg_chain f a b) t)
Proof
  completeInduct_on `n` >> Cases_on `n`
  >- simp[Once run_blocks_def, terminates_def] >>
  rename1 `SUC m` >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `run_blocks _ _ _ _ = _`
    (mp_tac o ONCE_REWRITE_RULE [run_blocks_unfold]) >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> simp[] >> strip_tac
  >- gvs[terminates_def] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  Cases_on `run_block m C bb s` >> gvs[]
  >- (`~v.vs_halted` by metis_tac[venomExecPropsTheory.run_block_OK_not_halted] >>
      gvs[] >> Cases_on `bb.bb_label = a.bb_label`
      >- suspend "pair" >> suspend "single") >>
  irule chain_terminal_forward_fuel >> goal_assum (drule_at Any) >>
  simp[terminates_def] >> metis_tac[]
QED

Resume chain_runs_forward_fuel[single]:
  `scfg_bprefix C f s0 v` by
    metis_tac[scfg_bprefix_single, scfg_bprefix_trans] >>
  `!w. scfg_chain_exit a b v w ==>
     frame_result_rel (run_blocks m C f v)
       (run_blocks m C (scfg_chain f a b) w)` by
    (rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[]) >>
  irule chain_continue_forward_fuel >> goal_assum (drule_at Any) >>
  simp[] >> metis_tac[]
QED

Resume chain_runs_forward_fuel[pair]:
  `bb = a` by metis_tac[venomExecProofsTheory.same_label_same_block,
    lookup_block_member_label] >> gvs[] >>
  drule_all chain_run_a_next >> strip_tac >>
  `scfg_bprefix C f s0 v` by
    metis_tac[scfg_bprefix_single, scfg_bprefix_trans] >>
  `lookup_block v.vs_current_bb f.fn_blocks = SOME b` by fs[] >>
  Cases_on `m`
  >- (qpat_x_assum `terminates (run_blocks 0 C f v)` mp_tac >>
      simp[Once run_blocks_def, terminates_def]) >>
  rename1 `run_block (SUC j) C a s = OK v` >>
  qpat_x_assum `terminates (run_blocks (SUC j) C f v)`
    (mp_tac o ONCE_REWRITE_RULE [run_blocks_unfold]) >> simp[] >>
  Cases_on `run_block j C b v` >> simp[] >> strip_tac
  >- suspend "pair_continue" >>
  gvs[terminates_def] >>
  `run_block (SUC j) C b v = run_block j C b v` by
    (irule run_block_fuel_mono >> simp[] >> qexists_tac `j` >>
     Cases_on `run_block j C b v` >> gvs[terminates_def]) >>
  `run_blocks (SUC j) C f v = run_block j C b v` by
    (Cases_on `run_block j C b v` >> gvs[run_blocks_unfold, terminates_def]) >>
  irule chain_terminal_forward_fuel >> goal_assum (drule_at Any) >>
  simp[terminates_def] >> metis_tac[]
QED

Resume chain_runs_forward_fuel[pair_continue]:
  rename1 `run_block j C b v = OK u` >>
  `~u.vs_halted` by metis_tac[venomExecPropsTheory.run_block_OK_not_halted] >>
  gvs[] >>
  `scfg_bprefix C f s0 u` by
    metis_tac[scfg_bprefix_single, scfg_bprefix_trans] >>
  `run_block (SUC j) C b v = OK u` by
    (irule run_block_fuel_mono_OK >> qexists_tac `j` >> simp[]) >>
  `!w. scfg_chain_exit a b u w ==>
     frame_result_rel (run_blocks j C f u)
       (run_blocks (SUC j) C (scfg_chain f a b) w)` by
    (rpt strip_tac >>
     `frame_result_rel (run_blocks j C f u)
        (run_blocks j C (scfg_chain f a b) w)` by
       (first_x_assum irule >> simp[] >> metis_tac[]) >>
     `terminates (run_blocks j C (scfg_chain f a b) w)` by
       metis_tac[frame_result_rel_terminates] >>
     drule run_blocks_terminates_mono >>
     disch_then (qspec_then `SUC j` mp_tac) >> simp[] >>
     disch_then SUBST1_TAC >> simp[]) >>
  `run_blocks (SUC j) C f v = run_blocks j C f u` by
    simp[run_blocks_unfold] >>
  irule chain_continue_forward_fuel >> goal_assum (drule_at Any) >>
  simp[] >> metis_tac[]
QED

Finalise chain_runs_forward_fuel[local]

Triviality chain_entry_runs_forward_fuel:
  merge_step_input f a b /\ fn_entry_state f s /\
  terminates (run_blocks n C f s) ==>
  frame_result_rel (run_blocks n C f s) (run_blocks n C (scfg_chain f a b) s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label f <> SOME b.bb_label` by metis_tac[scfg_merge_not_entry] >>
  `scfg_chain_exit a b s s /\ ~s.vs_halted` by
    (fs[scfg_chain_exit_def, fn_entry_state_def] >> metis_tac[]) >>
  mp_tac (Q.SPECL [`n`, `s`, `run_blocks n C f s`, `s`]
    (Q.INST [`s0` |-> `s`] chain_runs_forward_fuel)) >>
  simp[scfg_bprefix_rules] >> metis_tac[]
QED

Theorem scfg_djmp_chain_runs_forward_fuel:
  merge_input local f a b /\ fn_entry_state f s /\
  terminates (run_blocks n C f s) ==>
  frame_result_rel (run_blocks n C f s) (run_blocks n C (scfg_chain f a b) s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `bb_succs a = [b.bb_label]` by fs[can_merge_blocks_def] >>
  `(LAST a.bb_instructions).inst_opcode <> DJMP` by
    metis_tac[scfg_djmp_singleton_opcode] >>
  irule chain_entry_runs_forward_fuel >> simp[] >> first_assum ACCEPT_TAC
QED


Triviality chain_block_source_exists:
  wf_function f /\ fn_inst_wf f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ can_merge_blocks f a b /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb ==>
  ?r. chain_block_source n C a b bb s r
Proof
  strip_tac >> Cases_on `bb.bb_label = a.bb_label`
  >- (`bb = a` by metis_tac[lookup_block_member_label, optionTheory.SOME_11] >>
      qpat_x_assum `bb = a` SUBST_ALL_TAC >>
      Cases_on `run_block n C a s` >> simp[] >>
      drule_all chain_run_a_next >> metis_tac[]) >>
  metis_tac[]
QED

Triviality chain_block_source_prefix:
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  chain_block_source n C a b bb s (OK u) ==> scfg_bprefix C f s u
Proof
  strip_tac >>
  `~u.vs_halted` by metis_tac[venomExecPropsTheory.run_block_OK_not_halted] >>
  metis_tac[scfg_bprefix_single, scfg_bprefix_trans]
QED

Triviality chain_block_source_terminal:
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  chain_block_source n C a b bb s r /\ terminates r /\ (!u. r <> OK u) ==>
  ?k. run_blocks k C f s = r
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `chain_block_source _ _ _ _ _ _ _` strip_assume_tac
  >- metis_tac[scfg_run_block_terminal]
  >- metis_tac[scfg_run_block_terminal] >>
  rename1 `run_block n C bb s = OK x` >>
  `scfg_bprefix C f s x` by metis_tac[scfg_bprefix_single] >>
  `?m. run_blocks m C f x = r` by metis_tac[scfg_run_block_terminal] >>
  `!e. r <> Error e` by (Cases_on `r` >> gvs[terminates_def]) >>
  metis_tac[scfg_bprefix_continue]
QED

Theorem chain_runs_backward[local]:
  !n s t q. merge_step_input f a b /\ fn_entry_state f s0 /\
  scfg_bprefix C f s0 s /\ ~s.vs_halted /\ scfg_chain_exit a b s t /\
  run_blocks n C (scfg_chain f a b) t = q /\ terminates q ==>
  ?k. frame_result_rel (run_blocks k C f s) q
Proof
  Induct_on `n` >- simp[Once run_blocks_def, terminates_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `t.vs_current_bb = s.vs_current_bb /\ s.vs_current_bb <> b.bb_label` by
    fs[scfg_chain_exit_def] >>
  qpat_x_assum `run_blocks _ _ _ _ = _` (mp_tac o ONCE_REWRITE_RULE [run_blocks_unfold]) >>
  Cases_on `lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks` >>
  simp[] >> strip_tac
  >- gvs[terminates_def] >>
  rename1 `lookup_block _ _ = SOME bt` >>
  `a.bb_label <> b.bb_label` by metis_tac[can_merge_blocks_distinct] >>
  `b.bb_instructions <> []` by
    metis_tac[lookup_block_member_label, wf_function_def, bb_well_formed_def] >>
  `?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ bt = scfg_chain_block a b bb` by
    (qpat_x_assum `lookup_block _ (scfg_chain _ _ _).fn_blocks = _` mp_tac >>
     simp[scfg_djmp_chain_lookup] >>
     Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> gvs[scfg_djmp_chain_lookup]) >>
  SUBGOAL_THEN (Term `?r. chain_block_source n C a b bb s r`)
    (qx_choose_then `r` assume_tac)
  >- metis_tac[chain_block_source_exists] >>
  `terminates r /\ (!u. r <> OK u) ==> ?k. run_blocks k C f s = r` by
    metis_tac[chain_block_source_terminal] >>
  `!u. r = OK u ==> scfg_bprefix C f s u` by
    metis_tac[chain_block_source_prefix] >>
  drule_all chain_block_match >>
  qpat_x_assum `chain_block_source _ _ _ _ _ _ _` kall_tac >>
  disch_then (qx_choose_then `bt0` (qx_choose_then `z` (map_every assume_tac o CONJUNCTS))) >>
  `bt0 = bt` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bt0 = bt` SUBST_ALL_TAC >>
  Cases_on `z` >> fs[]
  >- suspend "continue" >>
  fs[terminates_def] >>
  `terminates r /\ (!u. r <> OK u)` by (Cases_on `r` >> gvs[scfg_result_def, terminates_def]) >>
  `?k. run_blocks k C f s = r` by (fs[terminates_def] >> metis_tac[]) >>
  qexists_tac `k` >> gvs[] >>
  irule scfg_result_terminal >> simp[]
QED

Resume chain_runs_backward[continue]:
  qpat_x_assum `terminates r /\ _ ==> _` kall_tac >>
  rename1 `run_block n C bt t = OK v` >>
  `~v.vs_halted` by metis_tac[venomExecPropsTheory.run_block_OK_not_halted] >>
  fs[] >>
  `?u. r = OK u` by (Cases_on `r` >> fs[scfg_result_def]) >>
  `scfg_chain_exit a b u v` by fs[] >>
  `scfg_bprefix C f s u /\ scfg_bprefix C f s0 u` by
    metis_tac[scfg_bprefix_trans] >>
  `~u.vs_halted` by
    (qpat_x_assum `scfg_chain_exit a b u v` mp_tac >>
     pure_rewrite_tac[scfg_chain_exit_def, scfg_payload_def] >> strip_tac >>
     qpat_x_assum `~v.vs_halted` mp_tac >>
     qpat_x_assum `v = scfg_ctrl _ _ _ u` (fn th => once_rewrite_tac[th]) >>
     simp[scfg_ctrl_def]) >>
  `?k. frame_result_rel (run_blocks k C f u) (run_blocks n C (scfg_chain f a b) v)` by
    (first_x_assum irule >> simp[] >> metis_tac[]) >>
  `!e. run_blocks k C f u <> Error e` by
    (drule frame_result_rel_terminates >>
     Cases_on `run_blocks k C f u` >> simp[terminates_def]) >>
  `?j. run_blocks j C f s = run_blocks k C f u` by
    (irule scfg_bprefix_continue >> goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  qexists_tac `j` >> metis_tac[]
QED

Finalise chain_runs_backward[local]

Triviality chain_entry_runs_backward:
  merge_step_input f a b /\ fn_entry_state f s /\
  terminates (run_blocks n C (scfg_chain f a b) s) ==>
  ?k. frame_result_rel (run_blocks k C f s) (run_blocks n C (scfg_chain f a b) s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label f <> SOME b.bb_label` by metis_tac[scfg_merge_not_entry] >>
  `scfg_chain_exit a b s s /\ ~s.vs_halted` by
    (fs[scfg_chain_exit_def, fn_entry_state_def] >> metis_tac[]) >>
  mp_tac (Q.SPECL [`n`, `s`, `s`, `run_blocks n C (scfg_chain f a b) s`]
    (Q.INST [`s0` |-> `s`] chain_runs_backward)) >>
  simp[scfg_bprefix_rules] >> metis_tac[]
QED

Theorem scfg_djmp_chain_runs_backward:
  merge_input local f a b /\ fn_entry_state f s /\
  terminates (run_blocks n C (scfg_chain f a b) s) ==>
  ?k. frame_result_rel (run_blocks k C f s) (run_blocks n C (scfg_chain f a b) s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `bb_succs a = [b.bb_label]` by fs[can_merge_blocks_def] >>
  `(LAST a.bb_instructions).inst_opcode <> DJMP` by
    metis_tac[scfg_djmp_singleton_opcode] >>
  irule chain_entry_runs_backward >> simp[] >> first_assum ACCEPT_TAC
QED


Theorem scfg_chain_bisim_o2:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ simplify_cfg_fn_ok f /\
  EVERY o2_label_positions_ok (fn_insts f) /\ fn_phi_labels_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  (LAST a.bb_instructions).inst_opcode <> DJMP ==>
  fn_bisim_fuel I f (scfg_chain f a b) /\ fn_bisim f (scfg_chain f a b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label f <> SOME b.bb_label` by metis_tac[scfg_merge_not_entry] >>
  `fn_entry_label (scfg_chain f a b) = fn_entry_label f /\
    (scfg_chain f a b).fn_name = f.fn_name` by simp[scfg_chain_def, scfg_chain_entry] >>
  `!bb i l. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
            MEM (Label l) i.inst_operands ==> fn_cfg_edge f l bb.bb_label` by
    metis_tac[fn_phi_labels_preds_def] >>
  simp[fn_bisim_fuel_def, fn_bisim_def] >>
  metis_tac[chain_entry_runs_forward_fuel, chain_entry_runs_backward]
QED
