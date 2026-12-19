Theory o2ScfgDjumpSccpShape
Ancestors
  o2ScfgDjumpSccp o2UnitShapeDefs unitShapeDefs venomWf venomWfProps
  venomInst venomState venomWeakSsaDefs venomInstructionPositionProps
  venomFnInstsProofs sccpDefs sccpProofsBase sccpCorrectnessProofs sccpWeakSsa dfAnalyzeDefs
  o1PassContract simplifyCfgDefs simplifyCfgLabelProps dretShapeDefs
  assignElimPreserve passSharedDefs venomExecProofs cfgTransform
  list relation indexedLists rich_list finite_map

Overload sccp_ins_image[local] = ``\f b n i.
  if (df_at sccp_bottom (sccp_df_analyze f) b n).sl_executable then
    sccp_inst (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals i
  else i``

Triviality sccp_operand_rewrite_wf:
  inst_wf i /\ i.inst_opcode <> PHI ==>
  inst_wf (i with inst_operands := MAP (const_subst_op vals) i.inst_operands)
Proof
  strip_tac >>
  qabbrev_tac `subs = FUN_FMAP (\v. const_subst_op vals (Var v)) (FDOM vals)` >>
  `subst_op_map subs = const_subst_op vals` by
    (simp[FUN_EQ_THM] >> Cases >> simp[Abbr `subs`, subst_op_map_def,
      FLOOKUP_FUN_FMAP, const_subst_op_def] >>
     IF_CASES_TAC >> simp[] >>
     `FLOOKUP vals s = NONE` by fs[flookup_thm] >>
     simp[const_lookup_def]) >>
  mp_tac (Q.INST [`m` |-> `subs`] pin_inst_wf) >>
  simp[subst_operands_map_def]
QED

Triviality sccp_inst_image_wf:
  inst_wf i ==> inst_wf (sccp_ins_image f b n i)
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI` >> simp[sccp_inst_phi_identity] >>
  mp_tac (SPEC_ALL scfg_sccp_inst_form) >> simp[] >> strip_tac
  >- simp[]
  >- metis_tac[sccp_operand_rewrite_wf] >>
  qpat_x_assum `inst_wf i` mp_tac >> simp[mk_nop_inst_def, inst_wf_def]
QED

Triviality sccp_image_fields:
  inst_wf i ==>
  (sccp_ins_image f b n i).inst_id = i.inst_id /\
  ((sccp_ins_image f b n i).inst_opcode = PHI <=> i.inst_opcode = PHI) /\
  (is_terminator (sccp_ins_image f b n i).inst_opcode <=> is_terminator i.inst_opcode)
Proof
  strip_tac >> mp_tac (SPEC_ALL scfg_sccp_inst_form) >> simp[] >>
  strip_tac >> gvs[mk_nop_inst_def, is_terminator_def]
QED

Triviality sccp_bb_wf:
  bb_well_formed bb /\ EVERY inst_wf bb.bb_instructions ==>
  bb_well_formed (sccp_transform_block f bb)
Proof
  strip_tac >>
  `LENGTH (sccp_transform_block f bb).bb_instructions = LENGTH bb.bb_instructions` by
    simp[scfg_sccp_block_image] >>
  `!n. n < LENGTH bb.bb_instructions ==>
     ((EL n (sccp_transform_block f bb).bb_instructions).inst_opcode = PHI <=>
      (EL n bb.bb_instructions).inst_opcode = PHI) /\
     (is_terminator (EL n (sccp_transform_block f bb).bb_instructions).inst_opcode <=>
      is_terminator (EL n bb.bb_instructions).inst_opcode)` by
    (rpt strip_tac >>
     `inst_wf (EL n bb.bb_instructions)` by fs[EVERY_EL] >>
     simp[scfg_sccp_block_image, EL_MAPi, sccp_image_fields]) >>
  fs[bb_well_formed_def] >> rpt strip_tac
  >- metis_tac[LENGTH_NIL]
  >- (`inst_wf (LAST bb.bb_instructions)` by metis_tac[EVERY_MEM, LAST_MEM] >>
      simp[sccp_last_index, sccp_image_fields])
  >- metis_tac[] >>
  metis_tac[arithmeticTheory.LESS_TRANS]
QED

Triviality sccp_block_ids:
  EVERY inst_wf bb.bb_instructions ==>
  MAP (\i. i.inst_id) (sccp_transform_block f bb).bb_instructions =
  MAP (\i. i.inst_id) bb.bb_instructions
Proof
  simp[LIST_EQ_REWRITE, scfg_sccp_block_image, EL_MAP, EL_MAPi, EVERY_EL, sccp_image_fields]
QED

Theorem scfg_sccp_wf:
  wf_function f /\ fn_inst_wf f /\ sccp_function f = SOME g ==>
  wf_function g /\ fn_inst_wf g
Proof
  strip_tac >> drule scfg_sccp_blocks >> strip_tac >>
  `!bb. MEM bb f.fn_blocks ==> EVERY inst_wf bb.bb_instructions` by
    metis_tac[fn_inst_wf_def, EVERY_MEM] >>
  `fn_inst_wf g` by
    (simp[fn_inst_wf_def, MEM_MAP, PULL_EXISTS, scfg_sccp_block_image, MEM_MAPi] >>
     metis_tac[sccp_inst_image_wf, EL_MEM, EVERY_MEM]) >>
  `fn_labels g = fn_labels f` by metis_tac[scfg_sccp_labels] >>
  fs[wf_function_def, fn_has_entry_def] >>
  simp[scfg_sccp_labels, MEM_MAP, PULL_EXISTS] >>
  conj_tac >- metis_tac[sccp_bb_wf] >>
  conj_tac
  >- (simp[fn_succs_closed_def, MEM_MAP, PULL_EXISTS, scfg_sccp_labels] >>
      rpt strip_tac >> rename1 `MEM x f.fn_blocks` >>
      `lookup_block x.bb_label f.fn_blocks = SOME x` by
        metis_tac[MEM_lookup_block, fn_labels_def] >>
      `lookup_block x.bb_label g.fn_blocks = SOME (sccp_transform_block f x)` by
        (drule lookup_block_sccp_fn_some >> simp[sccp_fn_def]) >>
      `fn_succ g x.bb_label succ` by simp[fn_succ_def] >>
      `fn_succ f x.bb_label succ` by metis_tac[scfg_sccp_succ_subset] >>
      qpat_x_assum `fn_succs_closed f` mp_tac >>
      simp[fn_succs_closed_def] >> metis_tac[fn_succ_def, optionTheory.SOME_11]) >>
  qpat_x_assum `fn_inst_ids_distinct f` mp_tac >>
  simp[fn_inst_ids_distinct_def, MAP_MAP_o, combinTheory.o_DEF] >>
  `MAP (\bb. MAP (\i. i.inst_id) (sccp_transform_block f bb).bb_instructions) f.fn_blocks =
   MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions) f.fn_blocks` by
    simp[MAP_EQ_f, sccp_block_ids] >>
  simp[]
QED

Triviality sccp_first_block_label:
  sccp_function f = SOME g /\ f.fn_blocks <> [] ==>
  (HD g.fn_blocks).bb_label = (HD f.fn_blocks).bb_label
Proof
  strip_tac >> drule scfg_sccp_blocks >> strip_tac >>
  Cases_on `f.fn_blocks` >> fs[scfg_sccp_block_image]
QED

Theorem scfg_sccp_entry_facts:
  wf_function f /\ fn_inst_wf f /\ sccp_function f = SOME g ==>
  (first_block_no_phi f ==> first_block_no_phi g) /\
  (first_block_no_preds f ==> first_block_no_preds g)
Proof
  strip_tac >> drule scfg_sccp_blocks >> strip_tac >>
  `f.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  conj_tac
  >- (Cases_on `f.fn_blocks` >> simp[first_block_no_phi_def, scfg_sccp_block_image] >>
      simp[EVERY_MEM, MEM_MAPi, PULL_EXISTS] >> rpt strip_tac >>
      `MEM h f.fn_blocks` by simp[] >>
      `MEM (EL n h.bb_instructions) h.bb_instructions` by metis_tac[EL_MEM] >>
      `inst_wf (EL n h.bb_instructions)` by metis_tac[fn_inst_wf_def] >>
      metis_tac[sccp_image_fields]) >>
  `(HD g.fn_blocks).bb_label = (HD f.fn_blocks).bb_label` by
    metis_tac[sccp_first_block_label] >>
  simp[first_block_no_preds_def, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `MEM bb f.fn_blocks` >>
  `lookup_block bb.bb_label f.fn_blocks = SOME bb` by
    metis_tac[wf_function_def, MEM_lookup_block, fn_labels_def] >>
  `lookup_block bb.bb_label g.fn_blocks = SOME (sccp_transform_block f bb)` by
    (drule lookup_block_sccp_fn_some >> simp[sccp_fn_def]) >>
  `fn_succ g bb.bb_label (HD f.fn_blocks).bb_label` by simp[fn_succ_def] >>
  `fn_succ f bb.bb_label (HD f.fn_blocks).bb_label` by metis_tac[scfg_sccp_succ_subset] >>
  qpat_x_assum `fn_succ f _ _` mp_tac >> simp[fn_succ_def]
QED

Theorem scfg_fn_ok_weak_ssa:
  ssa_weak f /\ first_block_no_phi f ==> simplify_cfg_fn_ok f
Proof
  simp[simplify_cfg_fn_ok_def, GSYM first_block_no_phi_def, ssa_weak_def] >>
  strip_tac >> conj_tac
  >- metis_tac[ssa_form_output_unique] >>
  rpt strip_tac >>
  `fn_cfg_edge f pred_bb.bb_label bb.bb_label` by
    (simp[fn_cfg_edge_def] >> metis_tac[]) >>
  metis_tac[fn_phis_cover_preds_def, phi_pairs_resolve_phi_some]
QED
