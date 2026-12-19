Theory o2ForwardingMakeSsaInput
Ancestors
  o2RowCopyForwarding o1PassContract cfgReachability cfgWf
  simplifyCfgRepairDataflow unitLabelMapIdentity unitShapeDefs venomInst venomWf list
  invokeCopyFwdOperandEdits readonlyInvokeCopyFwdPlan internalReturnCopyFwdDefs

Triviality output_writer_count:
  !insts. LENGTH (FILTER (\i. MEM v i.inst_outputs) insts) =
    LENGTH (FILTER (MEM v) (MAP (\i. i.inst_outputs) insts))
Proof
  Induct >> simp[] >> rw[]
QED

Triviality output_phi_block_origin:
  MAP (\bb. bb.bb_label) g.fn_blocks = MAP (\bb. bb.bb_label) f.fn_blocks /\
  MAP (\bb. FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions) g.fn_blocks =
    MAP (\bb. FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions) f.fn_blocks /\
  MEM bb g.fn_blocks /\ MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
  ?old. MEM old f.fn_blocks /\ old.bb_label = bb.bb_label /\ MEM i old.bb_instructions
Proof
  strip_tac >>
  `LENGTH g.fn_blocks = LENGTH f.fn_blocks` by metis_tac[LENGTH_MAP] >>
  qpat_x_assum `MEM bb g.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `bb = EL n g.fn_blocks` >>
  `n < LENGTH f.fn_blocks` by simp[] >>
  qexists_tac `EL n f.fn_blocks` >> simp[EL_MEM] >>
  qpat_x_assum `MAP (\bb. bb.bb_label) _ = _` (mp_tac o AP_TERM ``EL (n : num) : string list -> string``) >>
  qpat_x_assum `MAP (\bb. FILTER _ _) _ = _`
    (mp_tac o AP_TERM ``EL (n : num) : instruction list list -> instruction list``) >>
  simp[EL_MAP] >> strip_tac >> strip_tac >>
  qpat_x_assum `FILTER _ _ = FILTER _ _` (mp_tac o AP_TERM ``MEM (i : instruction)``) >>
  fs[MEM_FILTER]
QED

Theorem make_ssa_input_ok_cfg_phis_outputs:
  make_ssa_input_ok f /\ fn_defs_reach_uses g /\
  MAP (\bb. (bb.bb_label,bb_succs bb)) g.fn_blocks =
    MAP (\bb. (bb.bb_label,bb_succs bb)) f.fn_blocks /\
  MAP (\bb. FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions) g.fn_blocks =
    MAP (\bb. FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions) f.fn_blocks /\
  MAP (\i. i.inst_outputs) (fn_insts g) = MAP (\i. i.inst_outputs) (fn_insts f) ==>
  make_ssa_input_ok g
Proof
  strip_tac >> drule_then strip_assume_tac (BETA_RULE copy_row_cfg_labels_edges) >>
  `fn_entry_label g = fn_entry_label f` by
    (fs[fn_labels_def, fn_entry_label_def, entry_block_def] >>
     Cases_on `f.fn_blocks` >> Cases_on `g.fn_blocks` >> gvs[]) >>
  `all_reachable g` by
    (irule cfg_preserves_all_reachable >> qexists_tac `f` >> fs[make_ssa_input_ok_def]) >>
  `!bb i. MEM bb g.fn_blocks /\ MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
     ?old. MEM old f.fn_blocks /\ old.bb_label = bb.bb_label /\ MEM i old.bb_instructions` by
    (fs[fn_labels_def] >> metis_tac[output_phi_block_origin]) >>
  `!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) =
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))` by
    simp[output_writer_count] >>
  simp[make_ssa_input_ok_def] >> fs[make_ssa_input_ok_def] >> rpt conj_tac
  >- (simp[fn_phi_operands_single_def_def] >> fs[fn_phi_operands_single_def_def] >> metis_tac[])
  >- (simp[fn_phis_cover_preds_def] >> fs[fn_phis_cover_preds_def] >> metis_tac[])
  >- (simp[fn_phi_outputs_single_def_def] >> fs[fn_phi_outputs_single_def_def] >> metis_tac[])
  >- (simp[fn_phis_non_degenerate_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
      fs[fn_phis_non_degenerate_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem make_ssa_input_ok_reachable_fn:
  make_ssa_input_ok f /\
  (!bb i. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
    phi_well_formed i.inst_operands) ==>
  reachable_fn f = f
Proof
  strip_tac >>
  `FILTER (\bb. fn_reachable f bb.bb_label) f.fn_blocks = f.fn_blocks` by
    fs[FILTER_EQ_ID, EVERY_MEM, make_ssa_input_ok_def, all_reachable_def] >>
  simp[reachable_fn_def] >>
  `MAP (\bb. bb with bb_instructions := MAP (reachable_inst f bb.bb_label) bb.bb_instructions)
     f.fn_blocks = f.fn_blocks` suffices_by simp[] >>
  irule unitLabelMapIdentityTheory.MAP_eq_self >> rpt strip_tac >>
  rename1 `MEM bb f.fn_blocks` >>
  `MAP (reachable_inst f bb.bb_label) bb.bb_instructions = bb.bb_instructions` suffices_by simp[] >>
  irule unitLabelMapIdentityTheory.MAP_eq_self >> rpt strip_tac >>
  rename1 `MEM i bb.bb_instructions` >>
  Cases_on `i.inst_opcode = PHI` >> simp[reachable_inst_def] >>
  `filter_phi_ops (reachable_preds f bb.bb_label) i.inst_operands = i.inst_operands`
    suffices_by simp[] >>
  irule filter_phi_ops_all_preds >> simp[] >>
  rpt strip_tac >> simp[reachable_preds_def, MEM_FILTER, MEM_MAP, PULL_EXISTS] >>
  fs[make_ssa_input_ok_def, all_reachable_def] >> metis_tac[fn_cfg_edge_def]
QED

val same_phis = ``\i j.
  j.inst_opcode = PHI /\ j = i \/
  j.inst_opcode <> PHI /\ i.inst_opcode <> PHI``

Triviality same_phis_filter:
  !xs ys. LIST_REL ^same_phis xs ys ==>
    FILTER (\i. i.inst_opcode = PHI) ys = FILTER (\i. i.inst_opcode = PHI) xs
Proof
  ho_match_mp_tac LIST_REL_ind >> simp[] >> rpt strip_tac >> gvs[]
QED

Theorem ircf_edit_preserves_phis:
  ircf_try_forward ctx bb k = SOME xs /\ bb_well_formed bb ==>
  FILTER (\i. i.inst_opcode = PHI) xs = FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions
Proof
  strip_tac >> drule_all_then strip_assume_tac ircf_forwarded_operands >>
  drule_then strip_assume_tac ircf_try_forward_inst_fields >>
  irule same_phis_filter >> simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  Cases_on `(EL n xs).inst_opcode = PHI` >> simp[] >>
  Cases_on `n = k` >> gvs[] >> metis_tac[]
QED

Theorem ricf_edit_preserves_phis:
  ricf_event_ok edit bb /\ bb_well_formed bb ==>
  FILTER (\i. i.inst_opcode = PHI) (ricf_event_apply edit bb).bb_instructions =
    FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions
Proof
  strip_tac >> drule_all_then strip_assume_tac ricf_forwarded_operands >>
  irule same_phis_filter >> simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  Cases_on `(EL n (ricf_event_apply edit bb).bb_instructions).inst_opcode = PHI` >> simp[] >>
  mp_tac (Q.INST [`e` |-> `edit`, `i` |-> `n`] ricf_event_opcode) >>
  Cases_on `n = edit.rfe_index` >> gvs[] >> metis_tac[]
QED

Theorem forwarding_replace_block_make_ssa_input:
  make_ssa_input_ok f /\ fn_inst_wf f /\ fn_defs_reach_uses g /\
  f.fn_blocks = pre ++ [bb] ++ post /\
  g = f with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post /\
  MAP (\b. (b.bb_label,bb_succs b)) g.fn_blocks =
    MAP (\b. (b.bb_label,bb_succs b)) f.fn_blocks /\
  MAP (\i. i.inst_outputs) (fn_insts g) = MAP (\i. i.inst_outputs) (fn_insts f) /\
  FILTER (\i. i.inst_opcode = PHI) xs = FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions ==>
  make_ssa_input_ok g /\ reachable_fn f = f /\ reachable_fn g = g
Proof
  strip_tac >>
  `MAP (\b. FILTER (\i. i.inst_opcode = PHI) b.bb_instructions) g.fn_blocks =
    MAP (\b. FILTER (\i. i.inst_opcode = PHI) b.bb_instructions) f.fn_blocks` by
    simp[MAP_APPEND] >>
  drule_all_then (fn th => assume_tac th >> conj_tac >- ACCEPT_TAC th)
    make_ssa_input_ok_cfg_phis_outputs >>
  qpat_x_assum `g = _` kall_tac >>
  drule_then strip_assume_tac (BETA_RULE copy_row_cfg_labels_edges) >>
  `!b i. MEM b f.fn_blocks /\ MEM i b.bb_instructions /\ i.inst_opcode = PHI ==>
      phi_well_formed i.inst_operands` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `fn_inst_wf f` (mp_tac o REWRITE_RULE [fn_inst_wf_def]) >>
     disch_then (qspecl_then [`b`, `i`] mp_tac) >> simp[Once inst_wf_def]) >>
  conj_tac >- metis_tac[make_ssa_input_ok_reachable_fn] >>
  irule make_ssa_input_ok_reachable_fn >> asm_simp_tac bool_ss [] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `MEM b g.fn_blocks` >>
  mp_tac (Q.INST [`bb` |-> `b`] output_phi_block_origin) >>
  impl_tac >- fs[fn_labels_def] >>
  disch_then (qx_choose_then `old` strip_assume_tac) >>
  qpat_x_assum `!b i. MEM b f.fn_blocks /\ _ ==> _`
    (qspecl_then [`old`, `i`] mp_tac) >>
  asm_simp_tac bool_ss []
QED
