Theory o2ScfgDjumpBypassEntry
Ancestors
  simplifyCfgBypassRootedEntry simplifyCfgBypassStatic simplifyCfgBypassPaths
  simplifyCfgBypassEntry simplifyCfgBypassShape simplifyCfgBypassExec
  simplifyCfgBypassClosure simplifyCfgBypassPhiClosure simplifyCfgMergeEntry
  simplifyCfgControlExec
  simplifyCfgPhiSemantics simplifyCfgControl simplifyCfgAvailability
  simplifyCfgDefs o1PassLift venomWf venomWfProps venomExecSemantics
  venomExecProofs venomExecProps venomInst venomState cfgTransform list rich_list

Theorem scfg_djmp_bypass_lookup:
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_bypass_jump f a b /\ do_merge_jump f a b lm = SOME (g,lm') ==>
  lookup_block l g.fn_blocks =
    if l = b.bb_label then NONE
    else OPTION_MAP (scfg_bypass_block a b) (lookup_block l f.fn_blocks)
Proof
  strip_tac >>
  `?target t. bb_succs b = [target] /\ lookup_block target f.fn_blocks = SOME t` by
    (qpat_x_assum `do_merge_jump _ _ _ _ = _` mp_tac >>
     simp[do_merge_jump_def, AllCaseEqs()] >> metis_tac[]) >>
  drule_all scfg_bypass_lookup >> disch_then (qspec_then `l` mp_tac) >>
  `t.bb_label = target` by metis_tac[lookup_block_member_label] >>
  simp[scfg_bypass_block_def, scfg_bypass_image_def, scfg_bypass_term_def] >>
  Cases_on `l = b.bb_label` >> simp[] >>
  Cases_on `l = a.bb_label` >> simp[]
  >- (Cases_on `target = a.bb_label` >>
      simp[scfg_bypass_block_def, scfg_bypass_image_def, scfg_bypass_term_def,
        MAP_MAP_o, combinTheory.o_DEF]) >>
  Cases_on `l = target` >> simp[]
  >- (gvs[scfg_bypass_block_def, scfg_bypass_image_def, scfg_bypass_term_def] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  Cases_on `lookup_block l f.fn_blocks` >> simp[] >>
  `x.bb_label = l` by metis_tac[lookup_block_member_label] >>
  simp[scfg_bypass_block_def, scfg_bypass_image_def]
QED

Triviality bypass_eval_one_phi:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\
  a.bb_label <> b.bb_label /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  bb_succs b = [target] /\ lookup_block target f.fn_blocks = SOME dest /\
  phi_values_agree a.bb_label b.bb_label dest.bb_instructions /\
  MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
  fn_reachable f p /\ fn_cfg_edge f p bb.bb_label /\ s.vs_prev_bb = SOME p ==>
  eval_one_phi
    (scfg_ctrl c (SOME (if p = b.bb_label then a.bb_label else p)) n s)
    (scfg_bypass_image a.bb_label b.bb_label target bb.bb_label i) =
  eval_one_phi s i
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `bb.bb_label = target`
  >- (`bb = dest` by metis_tac[lookup_block_member_label, same_label_same_block] >>
      `bb_well_formed bb /\ inst_wf i` by
        metis_tac[wf_function_bb_well_formed, fn_inst_wf_every_bb, EVERY_MEM] >>
      `fn_reachable f bb.bb_label` by
        (fs[fn_reachable_def] >>
         metis_tac[relationTheory.RTC_SINGLE, relationTheory.RTC_TRANSITIVE,
                   relationTheory.transitive_def]) >>
      `?v. resolve_phi p i.inst_operands = SOME v` by
        (fs[fn_cfg_edge_def, simplify_cfg_fn_ok_def] >> metis_tac[]) >>
      `phi_well_formed i.inst_operands` by gvs[inst_wf_def] >>
      simp[scfg_bypass_image_phi] >> irule scfg_update_phi_bypass_eval_one >>
      simp[] >> qexists_tac `dest` >> gvs[]) >>
  `p <> b.bb_label` by metis_tac[scfg_bypass_outgoing, wf_function_def] >>
  simp[scfg_bypass_image_phi, eval_one_phi_def, scfg_ctrl_def] >>
  namedCases_on `i.inst_outputs` ["", "out outs"] >> simp[] >> Cases_on `outs` >> simp[] >>
  Cases_on `resolve_phi p i.inst_operands` >> simp[] >>
  metis_tac[scfg_ctrl_operand, scfg_ctrl_def]
QED

Theorem scfg_djmp_bypass_eval_phis:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\
  a.bb_label <> b.bb_label /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  bb_succs b = [target] /\ lookup_block target f.fn_blocks = SOME dest /\
  phi_values_agree a.bb_label b.bb_label dest.bb_instructions /\
  fn_entry_state f s0 /\ scfg_bprefix C f s0 s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb ==>
  eval_phis
    (scfg_ctrl s.vs_current_bb (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p)
      s.vs_prev_bb) n s)
    (scfg_bypass_block a b bb).bb_instructions =
  exec_result_map
    (scfg_ctrl s.vs_current_bb (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p)
      s.vs_prev_bb) n) (eval_phis s bb.bb_instructions)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_member_label] >>
  simp[scfg_bypass_block_def] >> irule scfg_eval_phis_map >>
  reverse conj_tac
  >- (rpt strip_tac >>
      `PHI <> JMP /\ PHI <> JNZ` by simp[] >>
      metis_tac[scfg_bypass_image_opcode]) >>
  rpt strip_tac >> drule_all scfg_bprefix_incoming >> strip_tac
  >- (gvs[fn_entry_state_def] >> metis_tac[scfg_phi_not_entry]) >>
  `fn_reachable f pb.bb_label` by
    (irule scfg_path_member_reachable >> qexists_tac `path` >>
     fs[scfg_path_defined_def] >> metis_tac[LAST_MEM]) >>
  qpat_x_assum `bb.bb_label = s.vs_current_bb` (SUBST_ALL_TAC o SYM) >>
  simp[] >> irule bypass_eval_one_phi >> simp[] >> metis_tac[]
QED
