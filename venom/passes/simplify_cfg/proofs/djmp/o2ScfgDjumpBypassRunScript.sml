Theory o2ScfgDjumpBypassRun
Ancestors
  o2ScfgDjumpBypassExec o2ScfgDjumpBypassEntry o2ScfgDjumpInvariantDefs o2UnitShapeDefs
  simplifyCfgBypassEntry simplifyCfgBypassClosure simplifyCfgBypassStatic
  simplifyCfgBypassRootedEntry simplifyCfgDefs simplifyCfgDataflow
  simplifyCfgControl simplifyCfgControlExec simplifyCfgMergeSegment simplifyCfgFragments
  simplifyCfgMergeGlobalRuns
  o1PassLift unitShapeDefs instIdxIndep cfgTransform passSimulationDefs contextCodegenRel venomInst venomWf venomState
  venomExecSemantics venomExecProofs venomExecProps list

Overload bypass_input[local] = ``\local f a b g.
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\ scfg_djmp_inv local f /\
  EVERY o2_label_positions_ok (fn_insts f) /\ first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  (?dest. lookup_block (HD (bb_succs b)) f.fn_blocks = SOME dest /\
          phi_values_agree a.bb_label b.bb_label dest.bb_instructions) /\
  (?lm lm'. do_merge_jump f a b lm = SOME (g,lm'))``

Overload bypass_step_input[local] = ``\f a b g.
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ (LAST b.bb_instructions).inst_opcode <> DJMP /\
  EVERY o2_label_positions_ok (fn_insts f) /\ first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  (?dest. lookup_block (HD (bb_succs b)) f.fn_blocks = SOME dest /\
          phi_values_agree a.bb_label b.bb_label dest.bb_instructions) /\
  (?lm lm'. do_merge_jump f a b lm = SOME (g,lm'))``

Triviality bypass_block_match:
  bypass_step_input f a b g /\ fn_entry_state f s0 /\ scfg_bprefix C f s0 s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  scfg_bypass_aligned a b s t /\ s.vs_inst_idx = 0 /\ ~s.vs_halted /\
  run_block k C bb s = r ==>
  ?q. run_block k C (scfg_bypass_block a b bb) t = q /\ scfg_result r q /\
    (!u v. r = OK u /\ q = OK v ==>
      scfg_bypass_aligned a b
        (if u.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) u else u) v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt (qpat_x_assum `?v. _` strip_assume_tac) >>
  `a.bb_label <> b.bb_label /\ LENGTH (bb_succs b) = 1` by
    metis_tac[can_bypass_jump_labels_distinct, can_bypass_jump_def, num_succs_def] >>
  `bb_succs b = [HD (bb_succs b)]` by
    (Cases_on `bb_succs b` >> gvs[LENGTH_EQ_NUM_compute]) >>
  drule_all scfg_djmp_bypass_eval_phis >>
  disch_then (qspec_then `0` assume_tac) >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >- suspend "phis" >>
  `eval_phis t (scfg_bypass_block a b bb).bb_instructions = Error e` by
    (qpat_x_assum `eval_phis (scfg_ctrl _ _ _ _) _ = _` mp_tac >>
     fs[exec_result_map_def, scfg_bypass_aligned_def]) >>
  `r = Error e` by
    (qpat_x_assum `run_block _ _ _ _ = r` mp_tac >> simp[run_block_def]) >>
  qexists_tac `r` >> simp[run_block_def]
QED

Resume bypass_block_match[phis]:
  rename1 `eval_phis s bb.bb_instructions = OK p` >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_member_label] >>
  `p.vs_current_bb = s.vs_current_bb /\ p.vs_prev_bb = s.vs_prev_bb /\ ~p.vs_halted` by
    (drule eval_phis_only_updates_vs_vars >> disch_then SUBST1_TAC >> simp[]) >>
  qabbrev_tac `u = p with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `v = (scfg_ctrl s.vs_current_bb
      (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb) 0 p)
        with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `bb.bb_label = u.vs_current_bb /\ ~u.vs_halted /\ scfg_bypass_aligned a b u v` by
    fs[Abbr `u`, Abbr `v`, scfg_bypass_aligned_def, scfg_ctrl_def] >>
  `eval_phis t (scfg_bypass_block a b bb).bb_instructions =
    OK (scfg_ctrl s.vs_current_bb
      (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb) 0 p)` by
    (qpat_x_assum `eval_phis (scfg_ctrl _ _ _ _) _ = _` mp_tac >>
     fs[exec_result_map_def, scfg_bypass_aligned_def]) >>
  `run_block k C bb s = exec_block k C bb u /\
    run_block k C (scfg_bypass_block a b bb) t =
    exec_block k C (scfg_bypass_block a b bb) v` by
    (pure_rewrite_tac[run_block_def] >>
     simp[Abbr `u`, Abbr `v`, scfg_bypass_phi_prefix_length]) >>
  `enters_block f s u` by simp[enters_block_def, Abbr `u`] >>
  `!i. get_instruction bb u.vs_inst_idx = SOME i ==> frame_reach C f s0 i u` by
    (drule_all scfg_rooted_entry_info >> simp[]) >>
  `fn_defs_reach_uses f` by fs[simplify_cfg_fn_ok_def] >>
  `?q. exec_block k C (scfg_bypass_block a b bb) v = q /\ scfg_result r q /\
       (!x y. r = OK x /\ q = OK y ==>
         scfg_bypass_aligned a b
           (if x.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) x else x) y)` by
    (irule scfg_bypass_exec_match_o2 >> simp[] >> metis_tac[]) >>
  qexists_tac `q` >> simp[]
QED

Finalise bypass_block_match[local]

Triviality bypass_block_forward:
  bypass_step_input f a b g /\ fn_entry_state f s0 /\ scfg_bprefix C f s0 s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  scfg_bypass_aligned a b s t /\ s.vs_inst_idx = 0 /\ ~s.vs_halted /\
  run_block k C bb s = r /\ terminates r ==>
  ?q. run_block k C (scfg_bypass_block a b bb) t = q /\ scfg_result r q /\
    (!u v. r = OK u /\ q = OK v ==>
      scfg_bypass_aligned a b
        (if u.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) u else u) v)
Proof
  strip_tac >> irule bypass_block_match >> metis_tac[]
QED

Triviality bypass_source_prefix:
  bypass_step_input f a b g /\ scfg_bprefix C f s0 s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ run_block n C bb s = OK u /\
  w = (if u.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) u else u) ==>
  scfg_bprefix C f u w /\ scfg_bprefix C f s0 w /\ w.vs_inst_idx = 0 /\ ~w.vs_halted
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `u.vs_inst_idx = 0 /\ ~u.vs_halted` by
    metis_tac[venomExecPropsTheory.run_block_OK_inst_idx_0,
              venomExecPropsTheory.run_block_OK_not_halted] >>
  `scfg_bprefix C f u w /\ w.vs_inst_idx = 0 /\ ~w.vs_halted` by
    (Cases_on `u.vs_current_bb = b.bb_label`
     >- (`w = jump_to (HD (bb_succs b)) u` by fs[] >>
         `w.vs_inst_idx = 0 /\ ~w.vs_halted` by gvs[jump_to_def] >>
         `fn_defs_reach_uses f` by fs[simplify_cfg_fn_ok_def] >>
         `run_block 0 C b u = OK w` by
           (qpat_assum `w = jump_to _ _` (once_rewrite_tac o single) >>
            irule scfg_bypass_singleton_run_o2 >> simp[] >> metis_tac[]) >>
         simp[] >> metis_tac[scfg_bprefix_single]) >>
     fs[scfg_bprefix_rules]) >>
  simp[] >> metis_tac[scfg_bprefix_single, scfg_bprefix_trans]
QED

Theorem bypass_runs_forward[local]:
  !n s t r. bypass_step_input f a b g /\ fn_entry_state f s0 /\
  scfg_bprefix C f s0 s /\ s.vs_inst_idx = 0 /\ ~s.vs_halted /\
  scfg_bypass_aligned a b s t /\ run_blocks n C f s = r /\ terminates r ==>
  frame_result_rel r (run_blocks n C g t)
Proof
  completeInduct_on `n` >> Cases_on `n`
  >- simp[Once run_blocks_def, terminates_def] >>
  rename1 `SUC m` >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `run_blocks _ _ _ _ = _`
    (mp_tac o ONCE_REWRITE_RULE [run_blocks_unfold]) >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> simp[] >> strip_tac
  >- gvs[terminates_def] >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` >>
  `lookup_block t.vs_current_bb g.fn_blocks = SOME (scfg_bypass_block a b bb)` by
    (drule_all scfg_djmp_bypass_lookup >> disch_then (qspec_then `t.vs_current_bb` mp_tac) >>
     gvs[scfg_bypass_aligned_def, scfg_ctrl_def]) >>
  Cases_on `run_block m C bb s` >> gvs[]
  >- suspend "continue" >>
  gvs[terminates_def] >>
  `terminates (run_block m C bb s)` by simp[terminates_def] >>
  `?q. run_block m C (scfg_bypass_block a b bb) t = q /\
       scfg_result (run_block m C bb s) q` by
    (mp_tac (Q.INST [`k` |-> `m`, `r` |-> `run_block m C bb s`] bypass_block_forward) >>
     simp[terminates_def] >> metis_tac[]) >>
  `frame_result_rel (run_block m C bb s) q` by
    (irule scfg_result_terminal >> simp[terminates_def]) >>
  Cases_on `q` >> gvs[scfg_result_def, run_blocks_unfold]
QED

Resume bypass_runs_forward[continue]:
  rename1 `run_block m C bb s = OK u` >>
  `~u.vs_halted` by metis_tac[venomExecPropsTheory.run_block_OK_not_halted] >>
  gvs[] >>
  `?q. run_block m C (scfg_bypass_block a b bb) t = q /\ scfg_result (OK u) q /\
       (!x y. OK u = OK x /\ q = OK y ==>
         scfg_bypass_aligned a b
           (if x.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) x else x) y)` by
    (irule bypass_block_forward >> simp[terminates_def] >> metis_tac[]) >>
  `?v. q = OK v` by (Cases_on `q` >> fs[scfg_result_def]) >>
  qpat_x_assum `q = OK v` SUBST_ALL_TAC >>
  qabbrev_tac `w = if u.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) u else u` >>
  `scfg_bypass_aligned a b w v` by fs[] >>
  `scfg_bprefix C f u w /\ scfg_bprefix C f s0 w /\ w.vs_inst_idx = 0 /\ ~w.vs_halted` by
    (irule bypass_source_prefix >> simp[Abbr `w`] >> metis_tac[]) >>
  `~v.vs_halted` by metis_tac[venomExecPropsTheory.run_block_OK_not_halted] >>
  qpat_assum `scfg_bprefix C f u w` (mp_then Any mp_tac scfg_bprefix_cancel_bounded) >>
  disch_then (qspecl_then [`m`, `run_blocks m C f u`] mp_tac) >>
  simp[] >> strip_tac >>
  `frame_result_rel (run_blocks m C f u) (run_blocks m' C g v)` by
    (qpat_assum `run_blocks m' C f w = _` (once_rewrite_tac o single o GSYM) >>
     first_x_assum irule >> simp[] >> metis_tac[]) >>
  `run_blocks m C g v = run_blocks m' C g v` by
    (irule run_blocks_terminates_mono >> simp[] >> metis_tac[frame_result_rel_terminates]) >>
  once_rewrite_tac[run_blocks_unfold] >> simp[]
QED

Finalise bypass_runs_forward[local]

Triviality bypass_entry_runs_forward_fuel:
  bypass_step_input f a b g /\ fn_entry_state f s /\
  terminates (run_blocks n C f s) ==>
  frame_result_rel (run_blocks n C f s) (run_blocks n C g s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label f <> SOME b.bb_label` by metis_tac[scfg_bypass_not_entry] >>
  `scfg_bypass_aligned a b s s /\ s.vs_inst_idx = 0 /\ ~s.vs_halted` by
    (fs[fn_entry_state_def, scfg_bypass_aligned_def, scfg_ctrl_def] >>
     conj_tac >- metis_tac[] >> simp[venom_state_component_equality]) >>
  mp_tac (Q.SPECL [`n`, `s`, `s`, `run_blocks n C f s`]
    (Q.INST [`s0` |-> `s`] bypass_runs_forward)) >>
  simp[scfg_bprefix_rules] >> metis_tac[]
QED

Theorem scfg_djmp_bypass_runs_forward_fuel:
  bypass_input local f a b g /\ fn_entry_state f s /\
  terminates (run_blocks n C f s) ==>
  frame_result_rel (run_blocks n C f s) (run_blocks n C g s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all scfg_djmp_bypass_opcodes >> strip_tac >>
  irule bypass_entry_runs_forward_fuel >> simp[] >> metis_tac[]
QED


Theorem bypass_runs_backward[local]:
  !n s t q. bypass_step_input f a b g /\ fn_entry_state f s0 /\
  scfg_bprefix C f s0 s /\ s.vs_inst_idx = 0 /\ ~s.vs_halted /\
  scfg_bypass_aligned a b s t /\ run_blocks n C g t = q /\ terminates q ==>
  ?k. frame_result_rel (run_blocks k C f s) q
Proof
  Induct_on `n` >- simp[Once run_blocks_def, terminates_def] >>
  rpt gen_tac >> strip_tac >>
  `t.vs_current_bb = s.vs_current_bb /\ s.vs_current_bb <> b.bb_label` by
    fs[scfg_bypass_aligned_def, scfg_ctrl_def] >>
  qpat_x_assum `run_blocks _ _ _ _ = _` (mp_tac o ONCE_REWRITE_RULE [run_blocks_unfold]) >>
  Cases_on `lookup_block t.vs_current_bb g.fn_blocks` >> simp[] >> strip_tac
  >- gvs[terminates_def] >>
  rename1 `lookup_block t.vs_current_bb g.fn_blocks = SOME bt` >>
  `?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ bt = scfg_bypass_block a b bb` by
    (drule_all scfg_djmp_bypass_lookup >>
     disch_then (qspec_then `t.vs_current_bb` mp_tac) >>
     Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> gvs[]) >>
  qpat_x_assum `bt = scfg_bypass_block a b bb` SUBST_ALL_TAC >>
  qabbrev_tac `r = run_block n C bb s` >>
  `?z. run_block n C (scfg_bypass_block a b bb) t = z /\ scfg_result r z /\
       (!x y. r = OK x /\ z = OK y ==>
         scfg_bypass_aligned a b
           (if x.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) x else x) y)` by
    (irule bypass_block_match >> simp[Abbr `r`] >> metis_tac[]) >>
  Cases_on `z` >> gvs[]
  >- suspend "continue" >>
  gvs[terminates_def] >>
  `frame_result_rel r (run_block n C (scfg_bypass_block a b bb) t)` by
    (irule scfg_result_terminal >> Cases_on `r` >> gvs[scfg_result_def, terminates_def]) >>
  `?k. run_blocks k C f s = r` by
    (irule scfg_run_block_terminal >> rpt conj_tac
     >- (Cases_on `r` >> gvs[scfg_result_def, terminates_def])
     >- (Cases_on `r` >> gvs[scfg_result_def, terminates_def]) >>
     qexistsl_tac [`bb`, `n`] >> simp[Abbr `r`]) >>
  qexists_tac `k` >> metis_tac[]
QED

Resume bypass_runs_backward[continue]:
  rename1 `run_block n C (scfg_bypass_block a b bb) t = OK v` >>
  `~v.vs_halted` by metis_tac[venomExecPropsTheory.run_block_OK_not_halted] >>
  gvs[] >>
  `?u. r = OK u` by (Cases_on `r` >> fs[scfg_result_def]) >>
  `run_block n C bb s = OK u` by fs[Abbr `r`] >>
  qabbrev_tac `w = if u.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) u else u` >>
  `scfg_bypass_aligned a b w v` by fs[] >>
  `scfg_bprefix C f u w /\ scfg_bprefix C f s0 w /\ w.vs_inst_idx = 0 /\ ~w.vs_halted` by
    (mp_tac (Q.INST [`n` |-> `n`, `w` |-> `w`]
       bypass_source_prefix) >> simp[Abbr `w`] >> metis_tac[]) >>
  `scfg_bprefix C f s w` by
    metis_tac[scfg_bprefix_single, scfg_bprefix_trans,
              venomExecPropsTheory.run_block_OK_not_halted] >>
  `?k. frame_result_rel (run_blocks k C f w) (run_blocks n C g v)` by
    (first_x_assum irule >> simp[] >> metis_tac[]) >>
  `!e. run_blocks k C f w <> Error e` by
    (drule frame_result_rel_terminates >>
     Cases_on `run_blocks k C f w` >> simp[terminates_def]) >>
  `?j. run_blocks j C f s = run_blocks k C f w` by
    (irule scfg_bprefix_continue >> goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  qexists_tac `j` >> simp[]
QED

Finalise bypass_runs_backward[local]

Triviality bypass_entry_runs_backward:
  bypass_step_input f a b g /\ fn_entry_state f s /\
  terminates (run_blocks n C g s) ==>
  ?k. frame_result_rel (run_blocks k C f s) (run_blocks n C g s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label f <> SOME b.bb_label` by metis_tac[scfg_bypass_not_entry] >>
  `scfg_bypass_aligned a b s s /\ s.vs_inst_idx = 0 /\ ~s.vs_halted` by
    (fs[fn_entry_state_def, scfg_bypass_aligned_def, scfg_ctrl_def] >>
     conj_tac >- metis_tac[] >> simp[venom_state_component_equality]) >>
  mp_tac (Q.SPECL [`n`, `s`, `s`, `run_blocks n C g s`]
    (Q.INST [`s0` |-> `s`] bypass_runs_backward)) >>
  simp[scfg_bprefix_rules] >> metis_tac[]
QED

Theorem scfg_djmp_bypass_runs_backward:
  bypass_input local f a b g /\ fn_entry_state f s /\
  terminates (run_blocks n C g s) ==>
  ?k. frame_result_rel (run_blocks k C f s) (run_blocks n C g s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all scfg_djmp_bypass_opcodes >> strip_tac >>
  irule bypass_entry_runs_backward >> simp[] >> metis_tac[]
QED


Theorem scfg_bypass_bisim_o2:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ simplify_cfg_fn_ok f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  lookup_block (HD (bb_succs b)) f.fn_blocks = SOME dest /\
  phi_values_agree a.bb_label b.bb_label dest.bb_instructions /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ (LAST b.bb_instructions).inst_opcode <> DJMP ==>
  fn_bisim_fuel I f g /\ fn_bisim f g
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label g = fn_entry_label f` by metis_tac[scfg_bypass_not_entry, scfg_bypass_entry] >>
  `g.fn_name = f.fn_name` by gvs[do_merge_jump_def, AllCaseEqs()] >>
  `bypass_step_input f a b g` by metis_tac[] >>
  simp[fn_bisim_fuel_def, fn_bisim_def] >>
  metis_tac[bypass_entry_runs_forward_fuel, bypass_entry_runs_backward]
QED
