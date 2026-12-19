Theory o2ScfgDjumpMergeEntry
Ancestors
  simplifyCfgMergeEntry simplifyCfgMergePaths simplifyCfgMergeStatic
  simplifyCfgStruct simplifyCfgControl simplifyCfgControlExec simplifyCfgDefs
  cfgTransform instIdxIndep venomExecSemantics venomExecProofs venomInst venomState venomWf
  list rich_list

Theorem scfg_djmp_chain_lookup:
  a.bb_label <> b.bb_label /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  b.bb_instructions <> [] ==>
  lookup_block l (scfg_chain f a b).fn_blocks =
  OPTION_MAP (scfg_chain_block a b)
    (if l = b.bb_label then NONE else lookup_block l f.fn_blocks)
Proof
  strip_tac >>
  simp[scfg_chain_def, scfg_succ_phi_lookup, scfg_chain_body_lookup,
       bb_succs_merge_blocks] >>
  Cases_on `l = b.bb_label` >- simp[] >>
  Cases_on `l = a.bb_label`
  >- (Cases_on `MEM a.bb_label (bb_succs b)` >>
      simp[scfg_chain_block_def, merge_blocks_def, scfg_phi_image_def]) >>
  Cases_on `lookup_block l f.fn_blocks` >> simp[] >>
  `x.bb_label = l` by metis_tac[lookup_block_member_label] >>
  simp[scfg_chain_block_def, scfg_phi_image_def] >>
  Cases_on `MEM l (bb_succs b)` >> simp[]
QED

Triviality chain_phi_resolve:
  wf_function f /\ MEM a f.fn_blocks /\ MEM b f.fn_blocks /\
  bb_succs a = [b.bb_label] /\ bb.bb_label <> b.bb_label /\
  fn_cfg_edge f p bb.bb_label /\ phi_well_formed i.inst_operands /\
  i.inst_opcode = PHI /\
  (!l. MEM (Label l) i.inst_operands ==> fn_cfg_edge f l bb.bb_label) ==>
  resolve_phi (if p = b.bb_label then a.bb_label else p)
    (scfg_phi_image a b bb.bb_label i).inst_operands =
  resolve_phi p i.inst_operands
Proof
  strip_tac >>
  `!l. fn_cfg_edge f a.bb_label l ==> l = b.bb_label` by
    (simp[fn_cfg_edge_def] >> rpt strip_tac >>
     `bb' = a` by metis_tac[wf_function_def, same_label_same_block] >>
     gvs[]) >>
  `p <> a.bb_label /\ ~MEM (Label a.bb_label) i.inst_operands` by
    metis_tac[] >>
  simp[scfg_phi_image_def] >> Cases_on `MEM bb.bb_label (bb_succs b)`
  >- (simp[subst_label_inst_def] >> irule scfg_resolve_phi_subst >> simp[]) >>
  `p <> b.bb_label` by
    (strip_tac >> gvs[fn_cfg_edge_def] >>
     `bb' = b` by metis_tac[wf_function_def, same_label_same_block] >>
     gvs[]) >>
  simp[]
QED

Triviality chain_phi_prefix:
  a.bb_instructions <> [] /\ (LAST a.bb_instructions).inst_opcode <> PHI /\
  no_phis b /\ (bb.bb_label = a.bb_label ==> bb = a) ==>
  phi_prefix_length (scfg_chain_block a b bb).bb_instructions =
    phi_prefix_length bb.bb_instructions /\
  eval_phis s (scfg_chain_block a b bb).bb_instructions =
    eval_phis s (MAP (scfg_phi_image a b bb.bb_label) bb.bb_instructions)
Proof
  strip_tac >> simp[scfg_chain_block_def] >>
  Cases_on `bb.bb_label = a.bb_label`
  >- (gvs[no_phis_def] >>
      qspecl_then [`MAP (scfg_phi_image a b a.bb_label) a.bb_instructions`]
        mp_tac (Q.INST [`ys` |->
          `MAP (scfg_phi_image a b a.bb_label) b.bb_instructions`] scfg_phi_splice) >>
      simp[MAP_FRONT, MAP_APPEND, LAST_MAP, EVERY_MAP] >>
      metis_tac[phi_prefix_length_map_congruent, scfg_phi_image_opcode]) >>
  simp[] >> irule phi_prefix_length_map_congruent >> simp[]
QED

Triviality cfg_entry_no_phis:
  simplify_cfg_fn_ok f /\ lookup_block l f.fn_blocks = SOME bb /\
  fn_entry_label f = SOME l ==>
  EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions
Proof
  Cases_on `f.fn_blocks` >>
  gvs[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm,
      simplify_cfg_fn_ok_def] >> strip_tac >> gvs[]
QED

Theorem scfg_djmp_chain_eval_phis:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\
  can_merge_blocks f a b /\ MEM a f.fn_blocks /\ MEM b f.fn_blocks /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  s.vs_current_bb <> b.bb_label /\
  (!i l. MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
          MEM (Label l) i.inst_operands ==> fn_cfg_edge f l bb.bb_label) /\
  (case s.vs_prev_bb of NONE => fn_entry_label f = SOME s.vs_current_bb
    | SOME p => fn_cfg_edge f p s.vs_current_bb) ==>
  phi_prefix_length (scfg_chain_block a b bb).bb_instructions =
    phi_prefix_length bb.bb_instructions /\
  eval_phis (scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb) n s)
    (scfg_chain_block a b bb).bb_instructions =
  exec_result_map (scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb) n)
    (eval_phis s bb.bb_instructions)
Proof
  strip_tac >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_member_label] >>
  `a.bb_instructions <> [] /\ is_terminator (LAST a.bb_instructions).inst_opcode` by
    metis_tac[wf_function_def, bb_well_formed_def] >>
  `(LAST a.bb_instructions).inst_opcode <> PHI` by
    (strip_tac >> fs[is_terminator_def]) >>
  `(bb.bb_label = a.bb_label ==> bb = a) /\ no_phis b /\ bb_succs a = [b.bb_label]` by
    metis_tac[wf_function_def, same_label_same_block, can_merge_blocks_def] >>
  `s.vs_prev_bb = NONE ==> EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    (strip_tac >> irule cfg_entry_no_phis >>
     fs[] >> metis_tac[]) >>
  simp[chain_phi_prefix] >> Cases_on `s.vs_prev_bb`
  >- (fs[] >> simp[EVERY_MAP, eval_phis_no_phis, exec_result_map_def]) >>
  fs[] >>
  irule scfg_eval_phis_map >> simp[] >> rpt strip_tac >>
  `inst_wf i` by (fs[fn_inst_wf_def] >> metis_tac[]) >>
  `phi_well_formed i.inst_operands` by gvs[inst_wf_def] >>
  `!l. MEM (Label l) i.inst_operands ==> fn_cfg_edge f l s.vs_current_bb` by
    (qpat_x_assum `!j l. MEM j bb.bb_instructions /\ _ ==> _`
      (qspec_then `i` mp_tac) >> simp[]) >>
  `resolve_phi (if x = b.bb_label then a.bb_label else x)
     (scfg_phi_image a b s.vs_current_bb i).inst_operands =
   resolve_phi x i.inst_operands` by
    (mp_tac (Q.INST [`p` |-> `x`] chain_phi_resolve) >> simp[]) >>
  simp[eval_one_phi_def, scfg_ctrl_def] >>
  namedCases_on `i.inst_outputs` ["", "out outs"] >> simp[] >>
  Cases_on `outs` >> simp[] >>
  Cases_on `resolve_phi x i.inst_operands` >> simp[] >>
  metis_tac[scfg_ctrl_operand, scfg_ctrl_def]
QED
