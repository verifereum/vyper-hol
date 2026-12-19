Theory o2ScfgDjumpSccp
Ancestors
  o2ScfgDjumpSccpFixed o2ScfgDjumpSccpLattice o2ScfgDjumpInvariantDefs
  o1PassContract venomPassDispatcher sccpCorrectnessProofs sccpProofsBase
  sccpDefs dfAnalyzeDefs simplifyCfgDefs simplifyCfgStruct passSharedDefs
  venomInst venomState venomWf venomWfProps venomWeakSsaDefs cfgTransform list relation
  simplifyCfgLabelProps simplifyCfgDataflow venomExecProofs venomFnInstsProofs
  indexedLists sccpWeakSsa o2ScfgDjumpSccpLiteral venomInstructionPositionProps
  o2ScfgDjumpSelectorTransport o2ScfgDjumpStablePath rich_list arithmetic pred_set pair

Triviality sccp_last:
  bb.bb_instructions <> [] ==>
  (sccp_transform_block fn bb).bb_instructions <> [] /\
  LAST (sccp_transform_block fn bb).bb_instructions =
    if (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label
          (PRE (LENGTH bb.bb_instructions))).sl_executable
    then sccp_inst
      (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label
         (PRE (LENGTH bb.bb_instructions))).sl_vals (LAST bb.bb_instructions)
    else LAST bb.bb_instructions
Proof
  strip_tac >>
  `LENGTH (sccp_transform_block fn bb).bb_instructions = LENGTH bb.bb_instructions` by
    simp[sccp_transform_block_def, sccp_bt_length] >>
  `(sccp_transform_block fn bb).bb_instructions <> []` by metis_tac[LENGTH_NIL] >>
  `PRE (LENGTH bb.bb_instructions) < LENGTH bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> gvs[]) >>
  simp[LAST_EL] >>
  simp[sccp_transform_block_def, sccp_bt_el]
QED

Triviality sccp_lookup_block:
  sccp_function fn = SOME fn' /\ lookup_block d fn.fn_blocks = SOME bb ==>
  lookup_block d fn'.fn_blocks = SOME (sccp_transform_block fn bb)
Proof
  strip_tac >> drule lookup_block_sccp_fn_some >> simp[sccp_fn_def]
QED

Triviality sccp_djmp_lists:
  sccp_function fn = SOME fn' /\ djmp_lists fn d l ==> djmp_lists fn' d l
Proof
  rw[djmp_lists_def] >>
  drule_all sccp_lookup_block >> strip_tac >>
  drule (GEN_ALL sccp_last) >> disch_then (qspec_then `fn` strip_assume_tac) >>
  qexists `sccp_transform_block fn bb` >>
  simp[] >> IF_CASES_TAC >> simp[sccp_inst_def] >>
  simp[MEM_MAP] >> qexists `Label l` >> simp[const_subst_op_def]
QED

Triviality sccp_cds_operand:
  wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  reachable fn e /\ cds_check local fn op ==>
  ?v. op = Var v /\
    const_subst_op (df_at sccp_bottom (sccp_df_analyze fn) e idx).sl_vals op = op
Proof
  strip_tac >>
  `?v. op = Var v` by (qpat_x_assum `cds_check _ _ _` mp_tac >>
    simp[Once cds_check_cases] >> metis_tac[]) >>
  gvs[] >>
  mp_tac (Q.SPECL [`local`, `fn`] scfg_djmp_sccp_class_state_reach) >> simp[] >>
  strip_tac >>
  first_x_assum (qspecl_then [`e`, `idx`] mp_tac) >>
  simp[trial_class_lattice_def, trial_class_var_def] >>
  disch_then (qspec_then `v` mp_tac) >>
  rw[trial_const_unknown_def, const_subst_op_def] >> gvs[]
QED

Triviality sccp_anchor_edge:
  sccp_function fn = SOME fn' /\ wf_function fn /\ fn_inst_wf fn /\
  fn_defs_reach_uses fn /\ fn_entry_label fn = SOME e /\
  lookup_block e fn.fn_blocks = SOME bb /\ bb.bb_instructions <> [] /\
  ((LAST bb.bb_instructions).inst_opcode = JMP /\
    (LAST bb.bb_instructions).inst_operands = [Label d] \/
   ?op f. (LAST bb.bb_instructions).inst_opcode = JNZ /\
     (LAST bb.bb_instructions).inst_operands = [op; Label d; Label f] /\
     cds_check local fn op) ==>
  fn_succ fn' e d
Proof
  strip_tac >>
  drule_all sccp_lookup_block >> strip_tac >>
  drule lookup_block_member_label >> strip_tac >>
  `reachable fn e` by (simp[reachable_def] >> metis_tac[RTC_REFL]) >>
  drule (GEN_ALL sccp_last) >> disch_then (qspec_then `fn` strip_assume_tac) >>
  simp[fn_succ_def] >> Cases_on `(sccp_transform_block fn bb).bb_instructions` >>
  gvs[bb_succs_def] >>
  IF_CASES_TAC >> simp[sccp_inst_def, get_successors_mem_label,
                      is_terminator_def, const_subst_op_def] >>
  drule_all sccp_cds_operand >>
  disch_then (qspec_then `PRE (LENGTH bb.bb_instructions)` strip_assume_tac) >>
  gvs[sccp_transform_block_def, sccp_block_transform_label, const_subst_op_def, get_successors_mem_label, is_terminator_def]
QED

Triviality sccp_anchor_reachable:
  wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  sccp_function fn = SOME fn' /\ djmp_anchored local fn d ==>
  reachable fn' d
Proof
  strip_tac >>
  `fn_entry_label fn' = fn_entry_label fn` by
    (mp_tac (Q.SPEC `fn` sccp_fn_entry_label) >> simp[sccp_fn_def]) >>
  fs[djmp_anchored_def] >> simp[reachable_def] >>
  Cases_on `e = d` >> simp[] >>
  `fn_succ fn' e d` by
    (irule sccp_anchor_edge >> qexistsl_tac [`ebb`, `fn`, `local`] >> gvs[] >>
     metis_tac[]) >>
  simp[RTC_SINGLE]
QED

Theorem sccp_pass_preserves_reachable_djmp:
  fn_pass_step rp (CFP_Simple VP_SCCP) unit s fn out /\
  wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  scfg_djmp_inv F fn /\ djmp_lists fn d l ==>
  reachable out.fpo_function d /\ djmp_lists out.fpo_function d l /\
  out.fpo_label_map = [] /\ out.fpo_data_relabels = []
Proof
  strip_tac >>
  `djmp_anchored F fn d` by
    (fs[scfg_djmp_inv_def, djmp_lists_def, is_djmp_block_def] >> metis_tac[]) >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp[fn_pass_step_def, execute_configured_fn_pass_def] >>
  strip_tac >> gvs[fn_pass_output_def] >>
  conj_tac >- metis_tac[sccp_anchor_reachable] >>
  metis_tac[sccp_djmp_lists]
QED

Overload sccp_ins_image[local] = ``\f b n i.
  if (df_at sccp_bottom (sccp_df_analyze f) b n).sl_executable then
    sccp_inst (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals i
  else i``

Theorem scfg_sccp_block_image:
  (sccp_transform_block f bb).bb_label = bb.bb_label /\
  (sccp_transform_block f bb).bb_instructions =
    MAPi (sccp_ins_image f bb.bb_label) bb.bb_instructions
Proof
  simp[sccp_transform_block_def, sccp_block_transform_label,
       LIST_EQ_REWRITE, sccp_bt_length, sccp_bt_el]
QED

Theorem scfg_sccp_inst_form:
  inst_wf i ==>
  (sccp_ins_image f b n i = i \/
   sccp_ins_image f b n i = i with inst_operands :=
     MAP (const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals)
       i.inst_operands \/
   (i.inst_opcode = JNZ /\
    ?c t e d. i.inst_operands = [c; Label t; Label e] /\
      (d = t \/ d = e) /\
      sccp_ins_image f b n i =
        i with <|inst_opcode := JMP; inst_operands := [Label d]|>) \/
   ((i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE) /\
      sccp_ins_image f b n i = mk_nop_inst i)) /\
  (sccp_ins_image f b n i).inst_outputs = i.inst_outputs
Proof
  strip_tac >>
  qabbrev_tac `lat = df_at sccp_bottom (sccp_df_analyze f) b n` >>
  Cases_on `lat.sl_executable` >> simp[] >>
  Cases_on `i.inst_opcode = PHI` >> simp[sccp_inst_def] >>
  IF_CASES_TAC
  >- (gvs[inst_wf_def, AllCaseEqs(), LENGTH_EQ_NUM_compute] >>
      rename1 `i.inst_operands = [c; Label t; Label e]` >>
      Cases_on `const_subst_op lat.sl_vals c` >>
      simp[const_subst_op_def] >> rw[] >> metis_tac[]) >>
  IF_CASES_TAC
  >- (gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      rename1 `i.inst_operands = [op]` >>
      Cases_on `const_subst_op lat.sl_vals op` >>
      simp[mk_nop_inst_def] >> rw[] >> simp[]) >>
  simp[]
QED

Triviality scfg_sccp_successor:
  inst_wf i /\ MEM d (get_successors (sccp_ins_image f b n i)) ==>
  MEM d (get_successors i)
Proof
  strip_tac >>
  mp_tac (SPEC_ALL scfg_sccp_inst_form) >>
  `!st op. get_label (const_subst_op st op) = get_label op` by
    (gen_tac >> Cases >> simp[const_subst_op_def, get_label_def] >>
     CASE_TAC >> simp[get_label_def]) >>
  simp[] >> strip_tac >>
  gvs[get_successors_def, mk_nop_inst_def, is_terminator_def, MAP_MAP_o,
      combinTheory.o_DEF, get_label_def, ETA_AX] >>
  IF_CASES_TAC >> simp[]
QED

Theorem scfg_sccp_succ_subset:
  sccp_function f = SOME g /\ fn_inst_wf f /\ fn_succ g a b ==>
  fn_succ f a b
Proof
  strip_tac >>
  `?bb. lookup_block a f.fn_blocks = SOME bb` by
    (Cases_on `lookup_block a f.fn_blocks` >> gvs[fn_succ_def] >>
     mp_tac (Q.SPECL [`a`, `f`] lookup_block_sccp_fn_none) >>
     simp[sccp_fn_def] >> metis_tac[]) >>
  drule_all sccp_lookup_block >> strip_tac >>
  Cases_on `bb.bb_instructions = []` >-
    gvs[fn_succ_def, bb_succs_def, scfg_sccp_block_image] >>
  drule (GEN_ALL sccp_last) >> disch_then (qspec_then `f` strip_assume_tac) >>
  qpat_x_assum `lookup_block a f.fn_blocks = SOME bb`
    (fn th => assume_tac th >> strip_assume_tac (MATCH_MP lookup_block_member_label th)) >>
  `inst_wf (LAST bb.bb_instructions)` by
    metis_tac[fn_inst_wf_def, rich_listTheory.LAST_MEM] >>
  fs[fn_succ_def] >>
  Cases_on `bb.bb_instructions` >>
  Cases_on `(sccp_transform_block f bb).bb_instructions` >>
  gvs[bb_succs_def] >>
  rename1 `bb.bb_instructions = h::rest` >>
  mp_tac (Q.INST [`i` |-> `LAST (h::rest)`, `b` |-> `bb.bb_label`,
    `n` |-> `LENGTH (rest:instruction list)`, `d` |-> `b`] scfg_sccp_successor) >> fs[]
QED

Theorem scfg_sccp_reachable_subset:
  sccp_function f = SOME g /\ fn_inst_wf f /\ reachable g b ==>
  reachable f b
Proof
  strip_tac >>
  `fn_entry_label g = fn_entry_label f` by
    (mp_tac (Q.SPEC `f` sccp_fn_entry_label) >> simp[sccp_fn_def]) >>
  fs[reachable_def] >>
  qpat_x_assum `RTC (fn_succ g) _ _` mp_tac >>
  match_mp_tac RTC_MONOTONE >>
  metis_tac[scfg_sccp_succ_subset]
QED

Theorem scfg_sccp_class_operand:
  wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\
  reachable f b /\ trial_class_var l f v ==>
  const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals (Var v) = Var v
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`l`, `f`] scfg_djmp_sccp_class_state_reach) >> simp[] >>
  strip_tac >>
  first_x_assum (qspecl_then [`b`, `n`] mp_tac) >>
  simp[trial_class_lattice_def] >>
  disch_then (qspec_then `v` mp_tac) >>
  rw[trial_const_unknown_def, const_subst_op_def] >> gvs[]
QED

Triviality scfg_sccp_guard_operand:
  wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\ reachable f b /\
  (sel_dep l f c \/ cds_check l f c) ==>
  ?v. c = Var v /\
    const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals c = c
Proof
  strip_tac >>
  `?v. c = Var v` by
    (pop_assum mp_tac >> simp[Once sel_dep_cases, Once cds_check_cases] >>
     metis_tac[]) >>
  gvs[] >> irule scfg_sccp_class_operand >> simp[] >>
  qexists_tac `l` >> simp[trial_class_var_def]
QED

Triviality scfg_sccp_same_successors:
  i.inst_opcode <> JNZ ==>
  get_successors (sccp_ins_image f b n i) = get_successors i
Proof
  `!st op. get_label (const_subst_op st op) = get_label op` by
    (gen_tac >> Cases >> simp[const_subst_op_def, get_label_def] >>
     CASE_TAC >> simp[get_label_def]) >>
  strip_tac >> simp[LET_THM] >> IF_CASES_TAC >> simp[] >>
  simp[sccp_inst_def] >> rpt IF_CASES_TAC >>
  simp[get_successors_def, is_terminator_def, MAP_MAP_o, combinTheory.o_DEF, ETA_AX] >>
  rpt CASE_TAC >> gvs[mk_nop_inst_def, get_successors_def, is_terminator_def]
QED

Theorem scfg_sccp_guarded_inst:
  wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\ reachable f b /\
  (i.inst_opcode = JNZ \/ i.inst_opcode = ASSERT) /\
  i.inst_operands = c :: ops /\ EVERY (\op. ?nm. op = Label nm) ops /\
  (sel_dep l f c \/ cds_check l f c) ==>
  sccp_ins_image f b n i = i
Proof
  strip_tac >>
  `?v. c = Var v /\
    const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals c = c` by
    (irule scfg_sccp_guard_operand >> simp[] >> qexists_tac `l` >> simp[]) >>
  `!st. MAP (const_subst_op st) ops = ops` by
    (simp[LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >>
     `?nm. EL x ops = Label nm` by fs[EVERY_EL] >>
     simp[const_subst_op_def]) >>
  gvs[LET_THM] >> IF_CASES_TAC >> simp[sccp_inst_def] >>
  rpt CASE_TAC >> gvs[] >>
  qpat_x_assum `i.inst_operands = _` (SUBST1_TAC o SYM) >> simp[]
QED

Theorem scfg_sccp_stable_edge:
  wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\
  sccp_function f = SOME g /\ reachable f a /\ stable_edge l f a b ==>
  fn_succ g a b
Proof
  simp[stable_edge_def] >> strip_tac >>
  drule_all sccp_lookup_block >> strip_tac >>
  drule (GEN_ALL sccp_last) >> disch_then (qspec_then `f` strip_assume_tac) >>
  `xb.bb_label = a /\ MEM xb f.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  `inst_wf (LAST xb.bb_instructions)` by
    metis_tac[fn_inst_wf_def, rich_listTheory.LAST_MEM] >>
  `get_successors (LAST (sccp_transform_block f xb).bb_instructions) =
   get_successors (LAST xb.bb_instructions)` by
    (Cases_on `(LAST xb.bb_instructions).inst_opcode = JNZ`
     >- (`?c t e. (LAST xb.bb_instructions).inst_operands = [c; Label t; Label e] /\
                  (sel_dep l f c \/ cds_check l f c)` by
           (fs[inst_wf_def, LENGTH_EQ_NUM_compute, AllCaseEqs()] >> metis_tac[CONS_11]) >>
         `sccp_ins_image f xb.bb_label (PRE (LENGTH xb.bb_instructions))
                          (LAST xb.bb_instructions) = LAST xb.bb_instructions` by
           (irule scfg_sccp_guarded_inst >> simp[] >>
            qexists_tac `l` >> simp[]) >>
         gvs[])
     >> mp_tac (Q.INST [`i` |-> `LAST xb.bb_instructions`, `b` |-> `xb.bb_label`,
          `n` |-> `PRE (LENGTH xb.bb_instructions)`] scfg_sccp_same_successors) >>
        simp[]) >>
  fs[fn_succ_def] >>
  Cases_on `xb.bb_instructions` >>
  Cases_on `(sccp_transform_block f xb).bb_instructions` >>
  gvs[bb_succs_def]
QED

Theorem scfg_sccp_blocks:
  sccp_function f = SOME g ==>
  g.fn_blocks = MAP (sccp_transform_block f) f.fn_blocks
Proof
  strip_tac >> mp_tac (Q.SPEC `f` sccp_fn_blocks) >> simp[sccp_fn_def]
QED

Theorem scfg_sccp_entry:
  sccp_function f = SOME g ==> fn_entry_label g = fn_entry_label f
Proof
  strip_tac >> mp_tac (Q.SPEC `f` sccp_fn_entry_label) >> simp[sccp_fn_def]
QED

Theorem scfg_sccp_labels:
  sccp_function f = SOME g ==> fn_labels g = fn_labels f
Proof
  strip_tac >> drule scfg_sccp_blocks >> strip_tac >>
  simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF, scfg_sccp_block_image]
QED

Triviality scfg_sccp_path_preimage:
  wf_function f /\ fn_inst_wf f /\ sccp_function f = SOME g /\
  is_fn_path g p ==>
  is_fn_path f p
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g)` by
    metis_tac[wf_function_def, scfg_sccp_labels] >>
  irule is_fn_path_edge_mono >> qexists_tac `g` >>
  simp[fn_cfg_edge_iff_fn_succ] >> metis_tac[scfg_sccp_succ_subset]
QED

Theorem scfg_sccp_live_definition:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ sccp_function f = SOME g /\
  reachable g b /\ MEM bb f.fn_blocks /\ bb.bb_label = b /\
  def_on_all_paths f bb use v /\
  lookup_block d f.fn_blocks = SOME db /\ MEM i db.bb_instructions /\
  MEM v i.inst_outputs ==>
  reachable g d
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g)` by
    metis_tac[wf_function_def, scfg_sccp_labels] >>
  `MEM db f.fn_blocks /\ db.bb_label = d` by metis_tac[lookup_block_member_label] >>
  `fn_reachable g b` by metis_tac[fn_reachable_iff_reachable] >>
  `fn_reachable f b` by
    metis_tac[scfg_sccp_reachable_subset, fn_reachable_iff_reachable] >>
  `ssa_form f` by fs[wf_ssa_def] >>
  `fn_dominates f d b` by
    (mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `db` |-> `db`,
       `di` |-> `i`, `v` |-> `v`, `use_opt` |-> `use`]
       def_on_all_paths_dominating_witness) >> simp[]) >>
  qpat_x_assum `fn_reachable g b` (strip_assume_tac o REWRITE_RULE [fn_reachable_def]) >>
  drule rtc_to_fn_path >> strip_tac >>
  `is_fn_path f path` by metis_tac[scfg_sccp_path_preimage] >>
  `MEM d path` by metis_tac[fn_dominates_def, scfg_sccp_entry] >>
  `fn_reachable g (HD path)` by (simp[fn_reachable_def] >> metis_tac[RTC_REFL]) >>
  metis_tac[is_fn_path_all_reachable, fn_reachable_iff_reachable]
QED

Triviality scfg_sccp_inst_outputs:
  fn_inst_wf f /\ MEM bb f.fn_blocks /\ n < LENGTH bb.bb_instructions ==>
  (EL n (sccp_transform_block f bb).bb_instructions).inst_outputs =
  (EL n bb.bb_instructions).inst_outputs
Proof
  strip_tac >> simp[scfg_sccp_block_image] >>
  mp_tac (Q.INST [`i` |-> `EL n bb.bb_instructions`, `b` |-> `bb.bb_label`]
    scfg_sccp_inst_form) >>
  `inst_wf (EL n bb.bb_instructions)` by metis_tac[fn_inst_wf_def, EL_MEM] >>
  simp[]
QED

Theorem scfg_sccp_def_image:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ sccp_function f = SOME g /\
  lookup_block d f.fn_blocks = SOME bb /\ reachable g d /\
  n < LENGTH bb.bb_instructions /\ fn_def_of f v (EL n bb.bb_instructions) ==>
  fn_def_of g v (EL n (sccp_transform_block f bb).bb_instructions)
Proof
  strip_tac >>
  drule_all sccp_lookup_block >> strip_tac >>
  `MEM bb f.fn_blocks /\ MEM (sccp_transform_block f bb) g.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  `ssa_form g` by metis_tac[sccp_ssa_weak, ssa_weak_def] >>
  `(EL n (sccp_transform_block f bb).bb_instructions).inst_outputs = [v]` by
    metis_tac[scfg_sccp_inst_outputs, fn_def_of_def] >>
  `MEM (EL n (sccp_transform_block f bb).bb_instructions)
        (sccp_transform_block f bb).bb_instructions` by
    (irule EL_MEM >> simp[scfg_sccp_block_image]) >>
  simp[fn_def_of_def] >> conj_tac >- metis_tac[] >>
  metis_tac[ssa_form_output_unique, fn_insts_mem_block, MEM]
QED

Overload scfg_sccp_input[local] = ``\f g.
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ sccp_function f = SOME g``

Overload sccp_arg_image[local] = ``\f b n op.
  if (df_at sccp_bottom (sccp_df_analyze f) b n).sl_executable then
    const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals op
  else op``

Triviality sccp_use_definition:
  scfg_sccp_input f g /\ lookup_block b f.fn_blocks = SOME bb /\
  reachable g b /\ def_on_all_paths f bb use v /\ fn_def_of f v i ==>
  ?d db n. lookup_block d f.fn_blocks = SOME db /\ reachable g d /\
    n < LENGTH db.bb_instructions /\ EL n db.bb_instructions = i /\
    fn_def_of g v (sccp_ins_image f d n i)
Proof
  strip_tac >>
  `wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ sccp_function f = SOME g` by
    fs[] >>
  `?d db. lookup_block d f.fn_blocks = SOME db /\ MEM i db.bb_instructions /\
          i.inst_outputs = [v]` by metis_tac[fn_def_of_def] >>
  `reachable g d` by
    (irule scfg_sccp_live_definition >> simp[] >>
     qexistsl_tac [`bb`, `db`, `f`, `i`, `use`, `v`] >>
     metis_tac[lookup_block_member_label, MEM]) >>
  `?n. n < LENGTH db.bb_instructions /\ EL n db.bb_instructions = i` by
    metis_tac[MEM_EL] >>
  `db.bb_label = d` by metis_tac[lookup_block_member_label] >>
  qexistsl_tac [`d`, `db`, `n`] >> simp[] >>
  mp_tac (Q.INST [`bb` |-> `db`] scfg_sccp_def_image) >> simp[scfg_sccp_block_image]
QED

Triviality sccp_def_for_operand:
  wf_ssa f /\ wf_function f /\ lookup_block d f.fn_blocks = SOME db /\
  MEM i db.bb_instructions /\ i.inst_opcode <> PHI /\ MEM (Var v) i.inst_operands ==>
  def_on_all_paths f db (SOME i) v
Proof
  metis_tac[wf_ssa_defs_reach_uses, fn_defs_reach_uses_def, lookup_block_member_label]
QED

Triviality sccp_unfolded_instruction:
  i.inst_opcode <> PHI /\ i.inst_opcode <> ASSERT /\
  i.inst_opcode <> ASSERT_UNREACHABLE /\ i.inst_opcode <> JNZ ==>
  sccp_ins_image f d n i =
    i with inst_operands := MAP (sccp_arg_image f d n) i.inst_operands
Proof
  strip_tac >> simp[LET_THM] >> IF_CASES_TAC >> simp[sccp_inst_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

Theorem scfg_sccp_use_literal:
  scfg_sccp_input f g /\ lit_of f op k /\
  lookup_block b f.fn_blocks = SOME bb /\ reachable g b /\
  (!v. op = Var v ==> def_on_all_paths f bb use v) ==>
  lit_of g (sccp_arg_image f b n op) k
Proof
  strip_tac >>
  qpat_x_assum `!v. op = Var v ==> _` mp_tac >>
  qpat_x_assum `reachable g b` mp_tac >>
  qpat_x_assum `lookup_block b f.fn_blocks = SOME bb` mp_tac >>
  MAP_EVERY qid_spec_tac [`n`, `use`, `bb`, `b`] >>
  qpat_x_assum `lit_of f op k` mp_tac >>
  MAP_EVERY qid_spec_tac [`k`, `op`] >>
  ho_match_mp_tac lit_of_strongind >> conj_tac
  >- simp[LET_THM, const_subst_op_def, lit_of_lit] >>
  simp[LET_THM, AND_IMP_INTRO] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `?d db m. lookup_block d f.fn_blocks = SOME db /\ reachable g d /\
     m < LENGTH db.bb_instructions /\ EL m db.bb_instructions = inst /\
     fn_def_of g z (sccp_ins_image f d m inst)` by
    (irule sccp_use_definition >> simp[] >> metis_tac[]) >>
  `sccp_ins_image f d m inst =
     inst with inst_operands := [sccp_arg_image f d m op]` by
    (mp_tac (Q.INST [`i` |-> `inst`, `n` |-> `m`] sccp_unfolded_instruction) >>
     simp[LET_THM]) >>
  `lit_of g (sccp_arg_image f d m op) k` by
    (first_x_assum (qspecl_then [`d`, `db`, `SOME inst`, `m`] mp_tac) >>
     simp[LET_THM] >> impl_tac
     >- (rpt strip_tac >> irule sccp_def_for_operand >>
         simp[] >> metis_tac[EL_MEM, MEM]) >>
     simp[]) >>
  `lit_of g (Var z) k` by
    (irule lit_of_copy >>
     qexistsl_tac [`sccp_ins_image f d m inst`, `sccp_arg_image f d m op`] >>
     simp[]) >>
  `lit_of f (Var z) k` by metis_tac[lit_of_copy] >>
  mp_tac (Q.INST [`op` |-> `Var z`] scfg_sccp_literal_subst) >>
  simp[] >> strip_tac >> simp[lit_of_lit] >> IF_CASES_TAC >> simp[lit_of_lit]
QED

Triviality sccp_arg_class:
  scfg_sccp_input f g /\ reachable g d /\ trial_class_var l f v ==>
  sccp_arg_image f d n (Var v) = Var v
Proof
  strip_tac >>
  `reachable f d /\ fn_defs_reach_uses f` by
    metis_tac[scfg_sccp_reachable_subset, wf_ssa_defs_reach_uses] >>
  mp_tac (Q.INST [`b` |-> `d`] scfg_sccp_class_operand) >>
  simp[LET_THM] >> strip_tac >> simp[]
QED

Triviality cds_word_var:
  cds_word f c ==> ?v. c = Var v
Proof
  simp[Once cds_word_cases] >> metis_tac[]
QED

Triviality sccp_arg_cds_word:
  scfg_sccp_input f g /\ reachable g d /\ cds_word f c ==>
  sccp_arg_image f d n c = c
Proof
  strip_tac >> drule cds_word_var >> strip_tac >> gvs[] >>
  mp_tac (Q.INST [`l` |-> `F`] sccp_arg_class) >> simp[trial_class_var_def]
QED

val sccp_open_def_tac =
  rename1 `fn_def_of f v i` >>
  `?d db m. lookup_block d f.fn_blocks = SOME db /\ reachable g d /\
     m < LENGTH db.bb_instructions /\ EL m db.bb_instructions = i /\
     fn_def_of g v (sccp_ins_image f d m i)` by
    (irule sccp_use_definition >> simp[] >> metis_tac[]) >>
  `MEM i db.bb_instructions` by metis_tac[EL_MEM]

Triviality sccp_use_cds_word:
  scfg_sccp_input f g ==>
  !c. cds_word f c ==> !b bb use. lookup_block b f.fn_blocks = SOME bb /\
    reachable g b /\ (!v. c = Var v ==> def_on_all_paths f bb use v) ==>
    cds_word g c
Proof
  strip_tac >> ho_match_mp_tac cds_word_strongind >>
  conj_tac >> rpt strip_tac >> sccp_open_def_tac
  >- (irule cds_word_root >>
      qexists_tac `sccp_ins_image f d m i` >>
      simp[LET_THM, sccp_inst_def] >> IF_CASES_TAC >> simp[])
  >> rename1 `i.inst_operands = [op]` >>
  `sccp_arg_image f d m op = op` by metis_tac[sccp_arg_cds_word] >>
  `cds_word g op` by
    (first_x_assum (qspecl_then [`d`, `db`, `SOME i`] mp_tac) >> simp[] >>
     impl_tac
     >- (rpt strip_tac >> irule sccp_def_for_operand >> simp[] >> metis_tac[MEM]) >>
     simp[]) >>
  `sccp_ins_image f d m i = i with inst_operands := [op]` by
    fs[sccp_unfolded_instruction, LET_THM] >>
  irule cds_word_copy >>
  qexistsl_tac [`sccp_ins_image f d m i`, `op`] >> simp[]
QED

Triviality sccp_split_index:
  !(xs:instruction list) n. n < LENGTH xs ==>
    xs = TAKE n xs ++ EL n xs :: DROP (SUC n) xs
Proof
  Induct >> simp[] >> gen_tac >> Cases >> simp[TAKE_def, EL_CONS] >>
  rename1 `k < LENGTH xs ==> _` >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[]
QED

Triviality sccp_cds_local_image:
  scfg_sccp_input f g /\ lookup_block d f.fn_blocks = SOME db /\
  reachable g d /\ n < LENGTH db.bb_instructions /\ EL n db.bb_instructions = i /\
  cds_local f i c ==>
  cds_local g (sccp_ins_image f d n i) c
Proof
  simp[cds_local_def] >> strip_tac >>
  `MEM i db.bb_instructions /\ MEM i bb.bb_instructions` by
    metis_tac[EL_MEM, MEM_APPEND, MEM] >>
  `bb = db` by
    metis_tac[wf_function_instruction_block, lookup_block_member_label] >>
  `db.bb_label = d` by metis_tac[lookup_block_member_label] >>
  `db.bb_instructions = pre ++ i::post` by
    metis_tac[APPEND_ASSOC_CONS, APPEND] >>
  `LENGTH pre = n` by
    (mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `db`, `cb` |-> `db`,
       `i` |-> `n`, `j` |-> `LENGTH (pre:instruction list)`]
       venomInstructionPositionPropsTheory.fn_inst_ids_distinct_position_unique) >>
     `EL (LENGTH pre) db.bb_instructions = i` by simp[EL_APPEND2] >>
     fs[wf_function_def] >> metis_tac[lookup_block_member_label]) >>
  qpat_x_assum `MEM ci pre` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `m < LENGTH pre` >>
  `m < LENGTH db.bb_instructions /\ EL m db.bb_instructions = ci` by
    simp[EL_APPEND1] >>
  `fn_def_of g v (sccp_ins_image f d m ci)` by
    (mp_tac (Q.INST [`bb` |-> `db`, `n` |-> `m`] scfg_sccp_def_image) >>
     fs[scfg_sccp_block_image, EL_APPEND1]) >>
  `lookup_block d g.fn_blocks = SOME (sccp_transform_block f db)` by
    metis_tac[sccp_lookup_block] >>
  `(sccp_ins_image f d m ci).inst_opcode = CALLDATASIZE` by
    (simp[LET_THM] >> IF_CASES_TAC >> fs[sccp_inst_def]) >>
  qabbrev_tac `out = (sccp_transform_block f db).bb_instructions` >>
  `m < n /\ n < LENGTH out` by simp[Abbr `out`, scfg_sccp_block_image, EL_APPEND1, EL_APPEND2] >>
  `EL n out = sccp_ins_image f d n i /\ EL m out = sccp_ins_image f d m ci` by
    simp[Abbr `out`, scfg_sccp_block_image, EL_APPEND1, EL_APPEND2] >>
  qexistsl_tac [`d`, `sccp_transform_block f db`, `TAKE n (out:instruction list)`,
    `DROP (SUC n) (out:instruction list)`, `sccp_ins_image f d m ci`, `v`] >>
  simp[] >> conj_tac
  >- (mp_tac (Q.SPECL [`out:instruction list`, `n`] sccp_split_index) >>
      fs[LET_THM, Once APPEND_ASSOC_CONS]) >>
  simp[MEM_EL] >> qexists_tac `m` >> simp[EL_TAKE]
QED

Triviality sccp_use_cds_operand:
  scfg_sccp_input f g /\ lookup_block d f.fn_blocks = SOME db /\
  reachable g d /\ m < LENGTH db.bb_instructions /\ EL m db.bb_instructions = i /\
  i.inst_opcode <> PHI /\ MEM c i.inst_operands /\ cds_operand l f i c ==>
  sccp_arg_image f d m c = c /\ cds_operand l g (sccp_ins_image f d m i) c
Proof
  strip_tac >> Cases_on `l` >> fs[cds_operand_def]
  >- (`cds_word f c` by (fs[cds_local_def] >> metis_tac[cds_word_root]) >>
      conj_tac >- metis_tac[sccp_arg_cds_word] >>
      mp_tac (Q.INST [`n` |-> `m`] sccp_cds_local_image) >> fs[]) >>
  conj_tac >- metis_tac[sccp_arg_cds_word] >>
  mp_tac (SPEC_ALL sccp_use_cds_word) >> fs[] >>
  disch_then (qspec_then `c` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`d`, `db`, `SOME i`] mp_tac) >>
  simp[] >> impl_tac
  >- (rpt strip_tac >> irule sccp_def_for_operand >> simp[] >> metis_tac[EL_MEM]) >>
  simp[]
QED

val sccp_cds_compare_tac = fn literal => fn rule =>
  rename1 `lit_of f imm _` >>
  `sccp_arg_image f d m c = c /\
     cds_operand l g (sccp_ins_image f d m i) c` by
    (mp_tac (Q.INST [`m` |-> `m`] sccp_use_cds_operand) >>
     simp[] >> metis_tac[MEM]) >>
  `lit_of g (sccp_arg_image f d m imm) ^literal` by
    (mp_tac (Q.INST [`op` |-> `imm`, `b` |-> `d`, `bb` |-> `db`,
        `use` |-> `SOME i`, `n` |-> `m`, `k` |-> `^literal`] scfg_sccp_use_literal) >>
     simp[] >> impl_tac
     >- (rpt strip_tac >> irule sccp_def_for_operand >> simp[] >> metis_tac[MEM]) >>
     simp[]) >>
  `sccp_ins_image f d m i = i with inst_operands :=
     MAP (sccp_arg_image f d m) i.inst_operands` by
    (mp_tac (Q.INST [`n` |-> `m`] sccp_unfolded_instruction) >> simp[]) >>
  irule rule >>
  qexistsl_tac [`c`, `sccp_ins_image f d m i`, `sccp_arg_image f d m imm`] >>
  gvs[LET_THM]

Triviality sccp_var_cds:
  cds_short l f op \/ cds_check l f op ==> ?v. op = Var v /\ trial_class_var l f v
Proof
  simp[Once cds_short_cases, Once cds_check_cases, trial_class_var_def] >>
  metis_tac[cds_short_rules, cds_check_rules]
QED

Triviality sccp_arg_cds:
  scfg_sccp_input f g /\ reachable g d /\
  (cds_short l f op \/ cds_check l f op) ==>
  sccp_arg_image f d n op = op
Proof
  strip_tac >>
  `?v. op = Var v /\ trial_class_var l f v` by metis_tac[sccp_var_cds] >>
  gvs[] >> mp_tac (SPEC_ALL sccp_arg_class) >> simp[]
QED

val sccp_class_unary_tac = fn rule =>
  rename1 `i.inst_operands = [op]` >>
  `sccp_arg_image f d m op = op` by metis_tac[sccp_arg_cds] >>
  `sccp_ins_image f d m i = i with inst_operands := [op]` by
    fs[sccp_unfolded_instruction, LET_THM] >>
  irule rule >>
  qexistsl_tac [`sccp_ins_image f d m i`, `op`] >> simp[]

val sccp_use_ih_tac =
  first_x_assum (qspecl_then [`d`, `db`, `SOME i`] mp_tac) >>
  simp[] >> impl_tac
  >- (rpt strip_tac >> irule sccp_def_for_operand >> simp[] >> metis_tac[MEM]) >>
  simp[]

Triviality sccp_use_cds_short:
  scfg_sccp_input f g ==>
  !c. cds_short l f c ==> !b bb use. lookup_block b f.fn_blocks = SOME bb /\
    reachable g b /\ (!v. c = Var v ==> def_on_all_paths f bb use v) ==>
    cds_short l g c
Proof
  strip_tac >> ho_match_mp_tac cds_short_strongind >>
  rpt conj_tac >> rpt strip_tac >> sccp_open_def_tac
  >- sccp_cds_compare_tac ``4w:256 word`` cds_short_lt
  >- sccp_cds_compare_tac ``4w:256 word`` cds_short_gt4 >>
  rename1 `i.inst_operands = [op]` >>
  `cds_short l g op` by sccp_use_ih_tac >>
  sccp_class_unary_tac cds_short_copy
QED

Theorem scfg_sccp_use_cds_check:
  scfg_sccp_input f g ==>
  !c. cds_check l f c ==> !b bb use. lookup_block b f.fn_blocks = SOME bb /\
    reachable g b /\ (!v. c = Var v ==> def_on_all_paths f bb use v) ==>
    cds_check l g c
Proof
  strip_tac >> ho_match_mp_tac cds_check_strongind >>
  rpt conj_tac >> rpt strip_tac >> sccp_open_def_tac
  >- (rename1 `i.inst_operands = [op]` >>
      `cds_short l g op` by
        (mp_tac (SPEC_ALL sccp_use_cds_short) >> fs[] >>
         disch_then (qspec_then `op` mp_tac) >> simp[] >>
         disch_then (qspecl_then [`d`, `db`, `SOME i`] mp_tac) >>
         simp[] >> impl_tac
         >- (rpt strip_tac >> irule sccp_def_for_operand >> simp[] >> metis_tac[MEM]) >>
         simp[]) >>
      sccp_class_unary_tac cds_check_iz)
  >- sccp_cds_compare_tac ``3w:256 word`` cds_check_gt
  >- sccp_cds_compare_tac ``3w:256 word`` cds_check_lt3 >>
  rename1 `i.inst_operands = [op]` >>
  `cds_check l g op` by sccp_use_ih_tac >>
  sccp_class_unary_tac cds_check_copy
QED

Triviality sccp_phi_image:
  i.inst_opcode = PHI ==> sccp_ins_image f d n i = i
Proof
  rw[sccp_inst_phi_identity]
QED

Triviality sccp_phi_has_pair:
  scfg_sccp_input f g /\ first_block_no_phi f /\
  lookup_block d f.fn_blocks = SOME db /\ reachable g d /\
  n < LENGTH db.bb_instructions /\ EL n db.bb_instructions = i /\
  i.inst_opcode = PHI ==>
  ?p op. MEM (p,op) (sccp_phi_pairs i.inst_operands) /\ reachable g p /\ fn_succ g p d
Proof
  strip_tac >>
  `MEM db f.fn_blocks /\ db.bb_label = d` by metis_tac[lookup_block_member_label] >>
  `MEM i db.bb_instructions` by metis_tac[EL_MEM] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `phi_well_formed i.inst_operands` by gvs[inst_wf_def] >>
  `?e. fn_entry_label g = SOME e /\ RTC (fn_succ g) e d` by fs[reachable_def] >>
  `fn_entry_label f = SOME e` by metis_tac[scfg_sccp_entry] >>
  `e <> d` by
    (strip_tac >>
     Cases_on `f.fn_blocks` >> fs[fn_entry_label_def, entry_block_def] >>
     `db = h` by fs[lookup_block_def, FIND_thm] >>
     gvs[first_block_no_phi_def, EVERY_MEM] >> metis_tac[]) >>
  `?p. reachable g p /\ fn_succ g p d` by metis_tac[RTC_CASES2, reachable_def] >>
  `MEM (sccp_transform_block f db) g.fn_blocks` by
    metis_tac[sccp_lookup_block, lookup_block_member_label] >>
  `MEM i (sccp_transform_block f db).bb_instructions` by
    (simp[scfg_sccp_block_image, MEM_MAPi] >>
     qexists_tac `n` >> simp[sccp_phi_image]) >>
  `fn_phis_cover_preds g` by metis_tac[sccp_ssa_weak, ssa_weak_def] >>
  `fn_cfg_edge g p (sccp_transform_block f db).bb_label` by
    (simp[scfg_sccp_block_image] >>
     `ALL_DISTINCT (fn_labels g)` by metis_tac[wf_function_def, scfg_sccp_labels] >>
     simp[fn_cfg_edge_iff_fn_succ]) >>
  `?v. MEM (p,v) (phi_pairs i.inst_operands)` by metis_tac[fn_phis_cover_preds_def] >>
  qexistsl_tac [`p`, `Var v`] >>
  simp[sccp_phi_pairs_well_formed, MEM_MAP, EXISTS_PROD]
QED

Triviality sccp_phi_source_operand:
  scfg_sccp_input f g /\ lookup_block d f.fn_blocks = SOME db /\
  MEM i db.bb_instructions /\ i.inst_opcode = PHI /\
  MEM (p,op) (sccp_phi_pairs i.inst_operands) /\ fn_succ g p d ==>
  ?pb v. lookup_block p f.fn_blocks = SOME pb /\ op = Var v /\
         def_on_all_paths f pb NONE v
Proof
  strip_tac >>
  `MEM db f.fn_blocks /\ db.bb_label = d` by metis_tac[lookup_block_member_label] >>
  `phi_well_formed i.inst_operands` by
    (imp_res_tac fn_inst_wf_def >> gvs[inst_wf_def]) >>
  `?v. op = Var v /\ MEM (p,v) (phi_pairs i.inst_operands)` by
    (fs[sccp_phi_pairs_well_formed, MEM_MAP, EXISTS_PROD] >> metis_tac[]) >>
  `fn_succ f p d` by metis_tac[scfg_sccp_succ_subset] >>
  `?pb. lookup_block p f.fn_blocks = SOME pb` by
    (gvs[fn_succ_def, AllCaseEqs()] >> metis_tac[]) >>
  `MEM pb f.fn_blocks /\ pb.bb_label = p` by metis_tac[lookup_block_member_label] >>
  `fn_cfg_edge f p d` by
    metis_tac[fn_cfg_edge_iff_fn_succ, wf_function_def] >>
  `fn_defs_reach_uses f` by metis_tac[wf_ssa_defs_reach_uses] >>
  qexistsl_tac [`pb`, `v`] >> simp[] >>
  metis_tac[fn_defs_reach_uses_def]
QED

Triviality sccp_arg_sel:
  scfg_sccp_input f g /\ reachable g d /\ sel_dep l f op ==>
  sccp_arg_image f d n op = op
Proof
  strip_tac >>
  `?v. op = Var v` by (qpat_x_assum `sel_dep _ _ _` mp_tac >>
    simp[Once sel_dep_cases] >> metis_tac[]) >>
  gvs[] >> mp_tac (SPEC_ALL sccp_arg_class) >> simp[trial_class_var_def]
QED

val sccp_sel_operand_tac = fn op_term =>
  mp_tac (Q.INST [`op` |-> op_term, `b` |-> `d`, `bb` |-> `db`,
    `use` |-> `SOME i`, `n` |-> `m`] scfg_sccp_use_literal) >>
  simp[] >> impl_tac
  >- (rpt strip_tac >> irule sccp_def_for_operand >> simp[] >> metis_tac[MEM]) >>
  simp[]

Theorem scfg_sccp_use_selector:
  scfg_sccp_input f g /\ first_block_no_phi f ==>
  !c. sel_dep l f c ==> !b bb use. lookup_block b f.fn_blocks = SOME bb /\
    reachable g b /\ (!v. c = Var v ==> def_on_all_paths f bb use v) ==>
    sel_dep l g c
Proof
  strip_tac >> ho_match_mp_tac sel_dep_strongind >>
  rpt conj_tac >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  sccp_open_def_tac
  >- (irule sel_dep_root >>
      qexists_tac `sccp_ins_image f d m i` >>
      simp[] >> IF_CASES_TAC >> simp[sccp_inst_def])
  >- (rename1 `lit_of f imm k` >> rename1 `sel_dep l f u` >>
      rename1 `EL m db.bb_instructions = i` >>
      `sel_dep l g u` by sccp_use_ih_tac >>
      `sccp_arg_image f d m u = u` by metis_tac[sccp_arg_sel] >>
      `lit_of g (sccp_arg_image f d m imm) k` by sccp_sel_operand_tac `imm` >>
      `sccp_ins_image f d m i =
         i with inst_operands := [sccp_arg_image f d m imm; u]` by
        simp[sccp_unfolded_instruction] >>
      irule sel_dep_shr >>
      qexistsl_tac [`sccp_ins_image f d m i`, `k`, `sccp_arg_image f d m imm`, `u`] >>
      gvs[])
  >- (rename1 `lit_of f imm k` >> rename1 `sel_dep l f u` >>
      rename1 `EL m db.bb_instructions = i` >>
      `i.inst_opcode <> PHI` by
        (qpat_x_assum `i.inst_opcode = _ \/ _` mp_tac >> simp[DISJ_IMP_THM]) >>
      `MEM u i.inst_operands /\ MEM imm i.inst_operands` by
        (qpat_x_assum `i.inst_operands = _ \/ _` mp_tac >> simp[DISJ_IMP_THM]) >>
      `sel_dep l g u` by sccp_use_ih_tac >>
      `sccp_arg_image f d m u = u` by metis_tac[sccp_arg_sel] >>
      `lit_of g (sccp_arg_image f d m imm) k` by sccp_sel_operand_tac `imm` >>
      `sccp_ins_image f d m i =
         i with inst_operands := MAP (sccp_arg_image f d m) i.inst_operands` by
        fs[sccp_unfolded_instruction] >>
      irule sel_dep_lit >>
      qexistsl_tac [`sccp_ins_image f d m i`, `k`, `sccp_arg_image f d m imm`, `u`] >>
      gvs[])
  >- (rename1 `i.inst_operands = [u]` >>
      `i.inst_opcode <> PHI` by
        (qpat_x_assum `i.inst_opcode = _ \/ _` mp_tac >> simp[DISJ_IMP_THM]) >>
      `sel_dep l g u` by sccp_use_ih_tac >>
      `sccp_arg_image f d m u = u` by metis_tac[sccp_arg_sel] >>
      `sccp_ins_image f d m i = i with inst_operands := [u]` by
        fs[sccp_unfolded_instruction] >>
      irule sel_dep_un >> qexistsl_tac [`sccp_ins_image f d m i`, `u`] >> gvs[])
  >- (rename1 `sel_dep l f u` >> rename1 `cds_check l f x` >>
      `MEM u i.inst_operands /\ MEM x i.inst_operands` by
        (qpat_x_assum `i.inst_operands = _ \/ _` mp_tac >> simp[DISJ_IMP_THM]) >>
      `sel_dep l g u` by sccp_use_ih_tac >>
      `cds_check l g x` by
        (mp_tac (SPEC_ALL scfg_sccp_use_cds_check) >> simp[] >>
         disch_then (qspec_then `x` mp_tac) >> simp[] >>
         disch_then (qspecl_then [`d`, `db`, `SOME i`] mp_tac) >>
         simp[] >> impl_tac
         >- (rpt strip_tac >> irule sccp_def_for_operand >> simp[] >> metis_tac[MEM]) >>
         simp[]) >>
      `sccp_arg_image f d m u = u /\ sccp_arg_image f d m x = x` by
        metis_tac[sccp_arg_sel, sccp_arg_cds] >>
      `sccp_ins_image f d m i = i` by
        (mp_tac (Q.INST [`n` |-> `m`] sccp_unfolded_instruction) >>
         fs[instruction_component_equality]) >>
      irule sel_dep_and >> qexistsl_tac [`i`, `u`, `x`] >> gvs[]) >>
  `d = bl` by metis_tac[lookup_block_member_label, wf_function_instruction_block] >>
  `fn_def_of g v i` by metis_tac[sccp_phi_image] >>
  `lookup_block d g.fn_blocks = SOME (sccp_transform_block f db)` by
    metis_tac[sccp_lookup_block] >>
  `MEM i (sccp_transform_block f db).bb_instructions` by
    (simp[scfg_sccp_block_image, MEM_MAPi] >> qexists_tac `m` >> simp[sccp_phi_image]) >>
  irule sel_dep_phi >> qexistsl_tac [`sccp_transform_block f db`, `d`, `i`] >> simp[] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> rename1 `MEM (p,op) _` >>
      `reachable f p /\ fn_succ f p d /\ fn_succ f p bl` by
        metis_tac[scfg_sccp_reachable_subset, scfg_sccp_succ_subset] >>
      `?pb w. lookup_block p f.fn_blocks = SOME pb /\ op = Var w /\
               def_on_all_paths f pb NONE w` by metis_tac[sccp_phi_source_operand] >>
      qpat_x_assum `!p op. MEM (p,op) _ /\ _ ==> _`
        (qspecl_then [`p`, `op`] mp_tac) >>
      simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`p`, `pb`, `NONE`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`n` |-> `m`] sccp_phi_has_pair) >> gvs[]
QED

Triviality sccp_guard_use:
  scfg_sccp_input f g /\ first_block_no_phi f /\
  lookup_block b f.fn_blocks = SOME bb /\ reachable g b /\
  MEM i bb.bb_instructions /\ i.inst_opcode <> PHI /\ MEM c i.inst_operands ==>
  (sel_dep l f c ==> sel_dep l g c) /\ (cds_check l f c ==> cds_check l g c)
Proof
  strip_tac >>
  `!v. c = Var v ==> def_on_all_paths f bb (SOME i) v` by
    metis_tac[sccp_def_for_operand] >>
  conj_tac >> strip_tac
  >- (mp_tac (SPEC_ALL scfg_sccp_use_selector) >> simp[] >>
      disch_then (qspec_then `c` mp_tac) >> simp[] >>
      disch_then (qspecl_then [`b`, `bb`, `SOME i`] mp_tac) >> simp[]) >>
  mp_tac (SPEC_ALL scfg_sccp_use_cds_check) >> simp[] >>
  disch_then (qspec_then `c` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`b`, `bb`, `SOME i`] mp_tac) >> simp[]
QED

Triviality sccp_guarded_at:
  scfg_sccp_input f g /\ first_block_no_phi f /\
  lookup_block b f.fn_blocks = SOME bb /\ reachable g b /\
  MEM i bb.bb_instructions /\ (i.inst_opcode = JNZ \/ i.inst_opcode = ASSERT) /\
  i.inst_operands = c :: ops /\ EVERY (\op. ?nm. op = Label nm) ops /\
  (sel_dep l f c \/ cds_check l f c) ==>
  sccp_ins_image f b n i = i /\
  (sel_dep l f c ==> sel_dep l g c) /\ (cds_check l f c ==> cds_check l g c)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `reachable f b` by metis_tac[scfg_sccp_reachable_subset] >>
  `fn_defs_reach_uses f` by metis_tac[wf_ssa_defs_reach_uses] >>
  conj_tac
  >- (irule scfg_sccp_guarded_inst >> simp[] >> qexists_tac `l` >> simp[]) >>
  `i.inst_opcode <> PHI` by
    (qpat_x_assum `i.inst_opcode = _ \/ _` mp_tac >> simp[DISJ_IMP_THM]) >>
  mp_tac (SPEC_ALL sccp_guard_use) >> simp[]
QED

Triviality sccp_asserts_prefix:
  scfg_sccp_input f g /\ first_block_no_phi f /\
  lookup_block b f.fn_blocks = SOME bb /\ reachable g b /\
  k <= LENGTH bb.bb_instructions /\
  asserts_cds l f (TAKE k bb.bb_instructions) ==>
  asserts_cds l g (TAKE k (sccp_transform_block f bb).bb_instructions)
Proof
  strip_tac >>
  `bb.bb_label = b /\ MEM bb f.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  simp[asserts_cds_def, MEM_EL, scfg_sccp_block_image] >>
  rpt gen_tac >> strip_tac >>
  rename1 `n < k` >> rename1 `i' = EL n (TAKE k _)` >>
  `n < LENGTH bb.bb_instructions` by decide_tac >>
  qabbrev_tac `i = EL n bb.bb_instructions` >>
  `i' = sccp_ins_image f b n i` by
    fs[Abbr `i`, EL_TAKE, EL_MAPi] >>
  qpat_x_assum `i' = sccp_ins_image f b n i` SUBST_ALL_TAC >>
  `MEM i bb.bb_instructions /\ MEM i (TAKE k bb.bb_instructions)` by
    (simp[Abbr `i`, EL_MEM, MEM_EL] >>
     qexists_tac `n` >> simp[EL_TAKE, arithmeticTheory.MIN_DEF]) >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `i.inst_opcode = ASSERT` by
    (mp_tac (SPEC_ALL scfg_sccp_inst_form) >>
     simp[] >> strip_tac >>
     qpat_x_assum `sccp_ins_image f b n i = _`
       (mp_tac o AP_TERM ``instruction_inst_opcode``) >>
     simp[mk_nop_inst_def]) >>
  `?c. i.inst_operands = [c] /\ cds_check l f c` by
    metis_tac[asserts_cds_def] >>
  mp_tac (Q.INST [`ops` |-> `[]:operand list`] sccp_guarded_at) >>
  simp[] >> metis_tac[]
QED

Triviality sccp_asserts_block:
  scfg_sccp_input f g /\ first_block_no_phi f /\
  lookup_block b f.fn_blocks = SOME bb /\ reachable g b /\
  asserts_cds l f bb.bb_instructions ==>
  asserts_cds l g (sccp_transform_block f bb).bb_instructions
Proof
  strip_tac >>
  mp_tac (Q.INST [`k` |-> `LENGTH bb.bb_instructions`] sccp_asserts_prefix) >>
  `LENGTH bb.bb_instructions = LENGTH (sccp_transform_block f bb).bb_instructions` by
    simp[scfg_sccp_block_image] >>
  simp[TAKE_LENGTH_TOO_LONG]
QED

Theorem sccp_last_index:
  bb.bb_instructions <> [] ==>
  (sccp_transform_block f bb).bb_instructions <> [] /\
  LAST (sccp_transform_block f bb).bb_instructions =
    sccp_ins_image f bb.bb_label (PRE (LENGTH bb.bb_instructions))
      (LAST bb.bb_instructions)
Proof
  metis_tac[sccp_last]
QED

Triviality sccp_bb_succs_last:
  bb.bb_instructions <> [] ==> bb_succs bb = REVERSE (nub (get_successors (LAST bb.bb_instructions)))
Proof
  Cases_on `bb.bb_instructions` >> simp[bb_succs_def]
QED

Triviality sccp_fixed_terminators:
  t.inst_opcode = JMP \/ t.inst_opcode = DJMP ==>
  (sccp_ins_image f b n t).inst_opcode = t.inst_opcode /\
  get_successors (sccp_ins_image f b n t) = get_successors t
Proof
  strip_tac >> simp[scfg_sccp_same_successors, sccp_unfolded_instruction]
QED

Triviality sccp_guarded_last:
  scfg_sccp_input f g /\ first_block_no_phi f /\
  lookup_block lbl f.fn_blocks = SOME bb /\ reachable g lbl /\
  bb.bb_instructions <> [] /\ LAST bb.bb_instructions = term_inst /\
  term_inst.inst_opcode = JNZ /\ term_inst.inst_operands = [c; yesop; noop] /\
  (sel_dep l f c \/ cds_check l f c) ==>
  LAST (sccp_transform_block f bb).bb_instructions = term_inst /\
  (sel_dep l f c ==> sel_dep l g c) /\ (cds_check l f c ==> cds_check l g c)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM term_inst bb.bb_instructions` by metis_tac[rich_listTheory.LAST_MEM] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_member_label] >>
  `?x y. yesop = Label x /\ noop = Label y` by
    (`inst_wf term_inst` by metis_tac[fn_inst_wf_def] >>
     qpat_x_assum `inst_wf term_inst` mp_tac >> simp[inst_wf_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`b` |-> `lbl`, `i` |-> `term_inst`, `n` |-> `PRE (LENGTH bb.bb_instructions)`,
    `ops` |-> `[yesop; noop]`] sccp_guarded_at) >>
  gvs[sccp_last_index]
QED

Theorem scfg_sccp_stable_edge_image:
  scfg_sccp_input f g /\ first_block_no_phi f /\ reachable g a /\
  stable_edge l f a b ==>
  stable_edge l g a b
Proof
  (simp[stable_edge_def] >> strip_tac >>
  qexists_tac `sccp_transform_block f xb` >>
  drule_all sccp_lookup_block >> strip_tac >>
  `MEM b (get_successors (LAST xb.bb_instructions))` by
    (qpat_x_assum `MEM b (bb_succs xb)` mp_tac >> simp[sccp_bb_succs_last]) >>
  drule sccp_last_index >> disch_then (qspec_then `f` strip_assume_tac))
  >- simp[sccp_bb_succs_last, sccp_fixed_terminators]
  >- simp[sccp_bb_succs_last, sccp_fixed_terminators] >>
  `sel_dep l f c \/ cds_check l f c` by metis_tac[] >>
  rename1 `(LAST xb.bb_instructions).inst_operands = [c; u; v]` >>
  mp_tac (Q.INST [`lbl` |-> `a`, `bb` |-> `xb`,
    `term_inst` |-> `LAST xb.bb_instructions`, `yesop` |-> `u`, `noop` |-> `v`] sccp_guarded_last) >>
  qpat_x_assum `LAST (sccp_transform_block f xb).bb_instructions = _` kall_tac >>
  simp[] >> strip_tac >>
  `fn_entry_label g = fn_entry_label f` by metis_tac[scfg_sccp_entry] >>
  simp[sccp_bb_succs_last] >> metis_tac[]
QED

Triviality sccp_reachable_rtc:
  reachable f a /\ RTC (fn_succ f) a b ==> reachable f b
Proof
  simp[reachable_def] >> metis_tac[RTC_TRANSITIVE, transitive_def]
QED

Triviality sccp_clean_rtc:
  scfg_sccp_input f g /\ first_block_no_phi f ==>
  !a b. RTC (\x y. stable_edge l f x y /\
      !xb. lookup_block x f.fn_blocks = SOME xb ==> asserts_cds l f xb.bb_instructions)
      a b ==>
    reachable g a ==>
    RTC (\x y. stable_edge l g x y /\
      !xb. lookup_block x g.fn_blocks = SOME xb ==> asserts_cds l g xb.bb_instructions)
      a b
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT >> simp[] >>
  rpt strip_tac >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> rename1 `stable_edge l f x y` >>
  `reachable f x` by metis_tac[scfg_sccp_reachable_subset] >>
  `fn_defs_reach_uses f` by metis_tac[wf_ssa_defs_reach_uses] >>
  `fn_succ g x y` by metis_tac[scfg_sccp_stable_edge] >>
  `reachable g y` by metis_tac[sccp_reachable_rtc, RTC_SINGLE] >>
  qexists_tac `y` >> simp[] >>
  conj_tac >- metis_tac[scfg_sccp_stable_edge_image] >>
  rpt strip_tac >>
  `?fb. lookup_block x f.fn_blocks = SOME fb` by
    (qpat_x_assum `stable_edge l f x y` mp_tac >>
     simp[stable_edge_def] >> metis_tac[]) >>
  `xb = sccp_transform_block f fb` by metis_tac[sccp_lookup_block, optionTheory.SOME_11] >>
  metis_tac[sccp_asserts_block]
QED

Theorem scfg_sccp_clean_path_image:
  scfg_sccp_input f g /\ first_block_no_phi f /\
  clean_path l f b i /\ lookup_block b f.fn_blocks = SOME bb /\
  n < LENGTH bb.bb_instructions /\ EL n bb.bb_instructions = i ==>
  reachable g b /\ clean_path l g b (sccp_ins_image f b n i)
Proof
  simp[clean_path_rtc] >> strip_tac >>
  `fn_entry_label g = SOME entry` by metis_tac[scfg_sccp_entry] >>
  `reachable g entry` by metis_tac[reachable_def, RTC_REFL] >>
  `RTC (\x y. stable_edge l g x y /\
    !xb. lookup_block x g.fn_blocks = SOME xb ==> asserts_cds l g xb.bb_instructions)
    entry b` by metis_tac[sccp_clean_rtc] >>
  `reachable g b` by
    (irule sccp_reachable_rtc >> qexists_tac `entry` >> simp[] >>
     qpat_x_assum `RTC _ entry b` mp_tac >> match_mp_tac RTC_MONOTONE >>
     simp[stable_edge_def, fn_succ_def] >> metis_tac[]) >>
  simp[] >>
  `bb' = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  qpat_x_assum `bb.bb_instructions = pre ++ [i] ++ post`
    (assume_tac o REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  `EL (LENGTH pre) bb.bb_instructions = i /\ LENGTH pre < LENGTH bb.bb_instructions` by
    simp[EL_APPEND2] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = b` by
    metis_tac[lookup_block_member_label] >>
  `LENGTH pre = n` by
    (mp_tac (Q.INST [`fn` |-> `f`, `cb` |-> `bb`,
       `i` |-> `LENGTH (pre:instruction list)`, `j` |-> `n`]
       venomInstructionPositionPropsTheory.fn_inst_ids_distinct_position_unique) >>
     fs[wf_function_def]) >>
  `TAKE n bb.bb_instructions = pre` by
    (qpat_x_assum `LENGTH pre = n` (SUBST1_TAC o SYM) >>
     simp[GSYM APPEND_ASSOC, TAKE_LENGTH_APPEND]) >>
  qabbrev_tac `out = (sccp_transform_block f bb).bb_instructions` >>
  `n < LENGTH out /\ EL n out = sccp_ins_image f b n i` by
    (qpat_x_assum `LENGTH pre = n` (SUBST1_TAC o SYM) >>
     simp[Abbr `out`, scfg_sccp_block_image, EL_MAPi, EL_APPEND2]) >>
  `lookup_block b g.fn_blocks = SOME (sccp_transform_block f bb)` by
    metis_tac[sccp_lookup_block] >>
  qexistsl_tac [`sccp_transform_block f bb`, `TAKE n out`, `DROP (SUC n) out`] >>
  simp[] >> conj_tac
  >- (mp_tac (Q.SPECL [`out:instruction list`, `n`] sccp_split_index) >>
      simp[LET_THM, Once (GSYM APPEND_ASSOC)]) >>
  qpat_x_assum `bb.bb_instructions = _` kall_tac >>
  `n <= LENGTH bb.bb_instructions` by decide_tac >>
  mp_tac (Q.INST [`k` |-> `n`] sccp_asserts_prefix) >>
  simp[Abbr `out`]
QED

Triviality sccp_lookup_preimage:
  sccp_function f = SOME g /\ lookup_block b g.fn_blocks = SOME gb ==>
  ?bb. lookup_block b f.fn_blocks = SOME bb /\ gb = sccp_transform_block f bb
Proof
  strip_tac >> Cases_on `lookup_block b f.fn_blocks`
  >- (mp_tac (Q.SPECL [`b`, `f`] lookup_block_sccp_fn_none) >>
      simp[sccp_fn_def]) >>
  metis_tac[sccp_lookup_block, optionTheory.SOME_11]
QED

Triviality sccp_jmp_last:
  bb.bb_instructions <> [] /\
  (LAST bb.bb_instructions).inst_opcode = JMP /\
  (LAST bb.bb_instructions).inst_operands = [Label d] ==>
  (sccp_transform_block f bb).bb_instructions <> [] /\
  LAST (sccp_transform_block f bb).bb_instructions = LAST bb.bb_instructions
Proof
  strip_tac >> drule sccp_last_index >> disch_then (qspec_then `f` strip_assume_tac) >>
  simp[sccp_unfolded_instruction, const_subst_op_def] >>
  simp[instruction_component_equality, LET_THM]
QED

Triviality sccp_djmp_preimage:
  scfg_sccp_input f g /\ is_djmp_block g d gb ==>
  ?bb. is_djmp_block f d bb /\ gb = sccp_transform_block f bb /\
       bb_succs gb = bb_succs bb /\ (!nm. djmp_lists g d nm ==> djmp_lists f d nm)
Proof
  simp[is_djmp_block_def] >> strip_tac >>
  drule_all sccp_lookup_preimage >> strip_tac >>
  qpat_x_assum `gb = _` SUBST_ALL_TAC >>
  `bb.bb_instructions <> []` by (strip_tac >> fs[scfg_sccp_block_image]) >>
  `inst_wf (LAST bb.bb_instructions)` by
    metis_tac[lookup_block_member_label, fn_inst_wf_def, rich_listTheory.LAST_MEM] >>
  drule sccp_last_index >> disch_then (qspec_then `f` strip_assume_tac) >>
  qabbrev_tac `i = LAST bb.bb_instructions` >>
  `i.inst_opcode = DJMP` by
    (mp_tac (Q.INST [`b` |-> `bb.bb_label`, `n` |-> `PRE (LENGTH bb.bb_instructions)`]
      scfg_sccp_inst_form) >>
     simp[] >> strip_tac >>
     qpat_x_assum `sccp_ins_image f bb.bb_label _ i = _`
       (mp_tac o AP_TERM ``instruction_inst_opcode``) >>
     simp[mk_nop_inst_def] >> fs[]) >>
  qexists_tac `bb` >> simp[sccp_bb_succs_last, scfg_sccp_same_successors] >>
  qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def] >>
  strip_tac >>
  `!st. MAP (const_subst_op st) label_ops = label_ops` by
    (qpat_x_assum `EVERY _ label_ops` mp_tac >>
     simp[EVERY_EL, LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >>
     first_x_assum (qspec_then `x` mp_tac) >> simp[] >>
     Cases_on `EL x label_ops` >> simp[get_label_def, const_subst_op_def]) >>
  simp[djmp_lists_def, sccp_unfolded_instruction, LET_THM] >>
  Cases_on `(df_at sccp_bottom (sccp_df_analyze f) bb.bb_label
    (PRE (LENGTH bb.bb_instructions))).sl_executable` >> simp[] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

Triviality sccp_djmp_list_edge:
  djmp_lists f d b ==> fn_succ f d b
Proof
  rw[djmp_lists_def, fn_succ_def] >>
  simp[sccp_bb_succs_last, get_successors_mem_label, is_terminator_def]
QED

Triviality sccp_jmp_out_image:
  sccp_function f = SOME g /\ Q SUBSET P /\ jmp_out f P x y ==>
  jmp_out g Q x y
Proof
  rw[jmp_out_def]
  >- metis_tac[SUBSET_DEF] >>
  qexists_tac `sccp_transform_block f xb` >>
  metis_tac[sccp_lookup_block, sccp_jmp_last]
QED

Triviality sccp_avoiding_preimage:
  scfg_sccp_input f g /\ Q = P INTER {x | reachable g x} ==>
  !a b. reach_avoiding g Q a b ==> reachable g a ==> reach_avoiding f P a b
Proof
  strip_tac >> simp[reach_avoiding_def] >>
  ho_match_mp_tac RTC_INDUCT >> simp[] >>
  rpt strip_tac >>
  rename1 `fn_succ g x y` >>
  `x NOTIN P` by gvs[] >>
  `reachable g y` by metis_tac[sccp_reachable_rtc, RTC_SINGLE] >>
  `fn_succ f x y` by metis_tac[scfg_sccp_succ_subset] >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> qexists_tac `y` >> simp[]
QED

Triviality sccp_entry_cds_jnz:
  scfg_sccp_input f g /\ first_block_no_phi f /\
  fn_entry_label f = SOME e /\ lookup_block e f.fn_blocks = SOME ebb /\
  ebb.bb_instructions <> [] /\ (LAST ebb.bb_instructions).inst_opcode = JNZ /\
  (LAST ebb.bb_instructions).inst_operands = [c; Label d; Label z] /\ cds_check l f c ==>
  fn_entry_label g = SOME e /\
  lookup_block e g.fn_blocks = SOME (sccp_transform_block f ebb) /\
  (sccp_transform_block f ebb).bb_instructions <> [] /\
  LAST (sccp_transform_block f ebb).bb_instructions = LAST ebb.bb_instructions /\
  cds_check l g c
Proof
  strip_tac >>
  `fn_entry_label g = SOME e` by metis_tac[scfg_sccp_entry] >>
  `reachable g e` by metis_tac[reachable_def, RTC_REFL] >>
  simp[] >>
  `lookup_block e g.fn_blocks = SOME (sccp_transform_block f ebb)` by
    metis_tac[sccp_lookup_block] >>
  `(sccp_transform_block f ebb).bb_instructions <> []` by metis_tac[sccp_last_index] >>
  simp[] >>
  mp_tac (Q.INST [`lbl` |-> `e`, `bb` |-> `ebb`, `term_inst` |-> `LAST ebb.bb_instructions`,
    `yesop` |-> `Label d`, `noop` |-> `Label z`] sccp_guarded_last) >>
  simp[]
QED

Triviality sccp_anchor_image:
  scfg_sccp_input f g /\ first_block_no_phi f /\ djmp_anchored l f d ==>
  djmp_anchored l g d
Proof
  (simp[djmp_anchored_def] >> strip_tac >>
  `fn_entry_label g = SOME e` by metis_tac[scfg_sccp_entry] >>
  `reachable g e` by metis_tac[reachable_def, RTC_REFL] >>
  `lookup_block e g.fn_blocks = SOME (sccp_transform_block f ebb)` by
    metis_tac[sccp_lookup_block] >>
  `asserts_cds l g (sccp_transform_block f ebb).bb_instructions` by metis_tac[sccp_asserts_block] >>
  qexistsl_tac [`e`, `sccp_transform_block f ebb`] >> simp[])
  >- metis_tac[sccp_jmp_last] >>
  disj2_tac >>
  rename1 `(LAST ebb.bb_instructions).inst_operands = [c; Label d; Label z]` >>
  mp_tac (SPEC_ALL sccp_entry_cds_jnz) >>
  simp[] >> metis_tac[]
QED

Triviality sccp_rtc_succ_preimage:
  scfg_sccp_input f g /\ RTC (fn_succ g) a b ==> RTC (fn_succ f) a b
Proof
  strip_tac >>
  qpat_x_assum `RTC (fn_succ g) _ _` mp_tac >> match_mp_tac RTC_MONOTONE >>
  metis_tac[scfg_sccp_succ_subset]
QED

Triviality sccp_sticky_regions:
  scfg_sccp_input f g /\ Q = P INTER {p | reachable g p} /\ reachable g e /\
  (!x. RTC (fn_succ f) t x ==> ~reach_avoiding f P e x) /\
  (!p. p IN P /\ reach_avoiding f P e p ==> RTC (jmp_out f P) e p) ==>
  (!x. RTC (fn_succ g) t x ==> ~reach_avoiding g Q e x) /\
  (!p. p IN Q /\ reach_avoiding g Q e p ==> RTC (jmp_out g Q) e p)
Proof
  strip_tac >> conj_tac
  >- metis_tac[sccp_rtc_succ_preimage, sccp_avoiding_preimage] >>
  `Q SUBSET P` by simp[] >>
  rpt strip_tac >>
  `p IN P` by metis_tac[SUBSET_DEF] >>
  `reach_avoiding f P e p` by metis_tac[sccp_avoiding_preimage] >>
  `RTC (jmp_out f P) e p` by metis_tac[] >>
  qpat_x_assum `RTC (jmp_out f P) e p` mp_tac >> match_mp_tac RTC_MONOTONE >>
  metis_tac[sccp_jmp_out_image]
QED

Triviality sccp_sticky_jnz:
  scfg_sccp_input f g /\ first_block_no_phi f /\
  Q = P INTER {p | reachable g p} /\ reachable g b /\
  lookup_block b f.fn_blocks = SOME bb /\ bb.bb_instructions <> [] /\
  LAST bb.bb_instructions = i /\ i.inst_opcode = JNZ /\
  i.inst_operands = [c; Label t; Label e] /\
  sel_dep l f c /\ clean_path l f b i /\
  (!x. RTC (fn_succ f) t x ==> ~reach_avoiding f P e x) /\
  (!p. p IN P /\ reach_avoiding f P e p ==> RTC (jmp_out f P) e p) ==>
  LAST (sccp_transform_block f bb).bb_instructions = i /\
  sel_dep l g c /\ clean_path l g b i /\
  (!x. RTC (fn_succ g) t x ==> ~reach_avoiding g Q e x) /\
  (!p. p IN Q /\ reach_avoiding g Q e p ==> RTC (jmp_out g Q) e p)
Proof
  strip_tac >>
  `(sccp_transform_block f bb).bb_instructions <> []` by metis_tac[sccp_last_index] >>
  mp_tac (Q.INST [`lbl` |-> `b`, `term_inst` |-> `i`, `yesop` |-> `Label t`,
    `noop` |-> `Label e`] sccp_guarded_last) >>
  simp[] >> strip_tac >> simp[] >>
  `lookup_block b g.fn_blocks = SOME (sccp_transform_block f bb)` by
    metis_tac[sccp_lookup_block] >>
  `fn_succ g b e` by
    (simp[fn_succ_def, sccp_bb_succs_last, get_successors_mem_label, is_terminator_def]) >>
  `reachable g e` by metis_tac[sccp_reachable_rtc, RTC_SINGLE] >>
  conj_tac >-
    (`bb.bb_label = b` by metis_tac[lookup_block_member_label] >>
     `LAST (sccp_transform_block f bb).bb_instructions =
       sccp_ins_image f b (PRE (LENGTH bb.bb_instructions)) i` by
       metis_tac[sccp_last_index] >>
     mp_tac (Q.INST [`n` |-> `PRE (LENGTH bb.bb_instructions)`] scfg_sccp_clean_path_image) >>
     `PRE (LENGTH bb.bb_instructions) < LENGTH bb.bb_instructions` by
       (Cases_on `bb.bb_instructions` >> fs[]) >>
     simp[GSYM LAST_EL] >> metis_tac[]) >>
  mp_tac (SPEC_ALL sccp_sticky_regions) >> simp[]
QED

Triviality sccp_sticky_assert:
  scfg_sccp_input f g /\ first_block_no_phi f /\
  lookup_block b f.fn_blocks = SOME bb /\ reachable g b /\ bb.bb_instructions <> [] /\
  MEM i (FRONT bb.bb_instructions) /\ i.inst_opcode = ASSERT /\
  i.inst_operands = [c] /\ sel_dep l f c /\ clean_path l f b i ==>
  MEM i (FRONT (sccp_transform_block f bb).bb_instructions) /\
  sel_dep l g c /\ clean_path l g b i
Proof
  simp[MEM_EL] >> strip_tac >> rename1 `n < LENGTH (FRONT bb.bb_instructions)` >>
  `n < LENGTH bb.bb_instructions /\ EL n bb.bb_instructions = i` by
    (fs[LENGTH_FRONT, FRONT_EL] >>
     Cases_on `bb.bb_instructions` >> fs[]) >>
  qpat_x_assum `i = EL n (FRONT bb.bb_instructions)` kall_tac >>
  `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
  mp_tac (Q.INST [`ops` |-> `[]:operand list`] sccp_guarded_at) >>
  simp[] >> strip_tac >> simp[] >>
  conj_tac
  >- (`(sccp_transform_block f bb).bb_instructions <> []` by
        metis_tac[sccp_last_index] >>
      `bb.bb_label = b` by metis_tac[lookup_block_member_label] >>
      `LENGTH (FRONT (sccp_transform_block f bb).bb_instructions) =
       LENGTH (FRONT bb.bb_instructions)` by
        simp[LENGTH_FRONT, scfg_sccp_block_image] >>
      qexists_tac `n` >> simp[FRONT_EL] >>
      simp[scfg_sccp_block_image, EL_MAPi]) >>
  mp_tac (SPEC_ALL scfg_sccp_clean_path_image) >> simp[]
QED

Triviality sccp_sink_image:
  scfg_sccp_input f g /\ lookup_block b f.fn_blocks = SOME bb /\ bb_succs bb = [] ==>
  bb_succs (sccp_transform_block f bb) = []
Proof
  strip_tac >>
  `lookup_block b g.fn_blocks = SOME (sccp_transform_block f bb)` by
    metis_tac[sccp_lookup_block] >>
  Cases_on `bb_succs (sccp_transform_block f bb)` >> simp[] >>
  `fn_succ g b h` by simp[fn_succ_def] >>
  `fn_succ f b h` by metis_tac[scfg_sccp_succ_subset] >>
  qpat_x_assum `fn_succ f b h` mp_tac >> simp[fn_succ_def]
QED

Triviality sccp_sticky_image:
  scfg_sccp_input f g /\ first_block_no_phi f /\
  Q = P INTER {p | reachable g p} /\ reachable g b /\
  djmp_sticky l f P b ==>
  djmp_sticky l g Q b
Proof
  (simp[djmp_sticky_def] >> strip_tac >>
   `lookup_block b g.fn_blocks = SOME (sccp_transform_block f bb)` by
     metis_tac[sccp_lookup_block] >>
   `(sccp_transform_block f bb).bb_instructions <> []` by metis_tac[sccp_last_index] >>
   qexists_tac `sccp_transform_block f bb` >> simp[])
  >- metis_tac[sccp_sink_image]
  >- (disj2_tac >> disj1_tac >>
      mp_tac (Q.INST [`i` |-> `LAST bb.bb_instructions`] sccp_sticky_jnz) >>
      simp[] >> metis_tac[])
  >- (disj2_tac >> disj2_tac >> disj1_tac >>
      rename1 `MEM i (FRONT bb.bb_instructions)` >>
      mp_tac (SPEC_ALL sccp_sticky_assert) >> simp[] >> metis_tac[]) >>
  disj2_tac >> disj2_tac >> disj2_tac >>
  rename1 `djmp_lists f d b` >>
  rename1 `(LAST ebb.bb_instructions).inst_operands = [c; Label d; Label b]` >>
  `djmp_lists g d b` by metis_tac[sccp_djmp_lists] >>
  mp_tac (Q.INST [`z` |-> `b`] sccp_entry_cds_jnz) >> simp[] >>
  strip_tac >> qexistsl_tac [`d`, `e`, `sccp_transform_block f ebb`, `c`] >> simp[]
QED

Theorem scfg_sccp_djmp_inv:
  scfg_sccp_input f g /\ first_block_no_phi f /\ scfg_djmp_inv l f ==>
  scfg_djmp_inv l g
Proof
  simp[scfg_djmp_inv_def] >> strip_tac >>
  `fn_defs_reach_uses f` by metis_tac[wf_ssa_defs_reach_uses] >>
  `!d gb. is_djmp_block g d gb ==>
    djmp_anchored l g d /\ asserts_cds l g gb.bb_instructions /\ 2 <= LENGTH (bb_succs gb)` by
    (rpt strip_tac >>
     drule_all sccp_djmp_preimage >> strip_tac >>
     `djmp_anchored l f d /\ asserts_cds l f bb.bb_instructions /\
      2 <= LENGTH (bb_succs bb)` by metis_tac[] >>
     `reachable g d` by metis_tac[sccp_anchor_reachable] >>
     gvs[is_djmp_block_def] >>
     metis_tac[sccp_anchor_image, sccp_asserts_block]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `P INTER {p | reachable g p}` >> conj_tac
  >- (simp[] >> rpt strip_tac >>
      rename1 `djmp_lists g d nm` >>
      drule_all sccp_djmp_preimage >> strip_tac >>
      `djmp_lists f d nm` by metis_tac[] >>
      `djmp_anchored l f d` by metis_tac[] >>
      `reachable g d /\ fn_succ g d nm` by
        metis_tac[sccp_anchor_reachable, sccp_djmp_list_edge] >>
      metis_tac[sccp_reachable_rtc, RTC_SINGLE]) >>
  simp[] >> rpt strip_tac >>
  `djmp_sticky l f P p` by metis_tac[] >>
  irule sccp_sticky_image >> simp[] >> qexistsl_tac [`P`, `f`] >> simp[]
QED

Theorem o2_sccp_preserves_djmp_inv:
  fn_pass_step rp (CFP_Simple VP_SCCP) unit s f out /\ wf_function f /\
  fn_inst_wf f /\ wf_ssa f /\ first_block_no_phi f /\ scfg_djmp_inv l f ==>
  scfg_djmp_inv l out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def] >>
  strip_tac >> gvs[fn_pass_output_def] >> metis_tac[scfg_sccp_djmp_inv]
QED
