Theory sccpWeakSsa
Ancestors
  sccpDefs sccpCorrectnessProofs passTransform dfAnalyzeDefs passSharedDefs
  simplifyCfgDataflow venomWf venomWfProps venomFnInstsProofs venomInst
  venomWeakSsaDefs venomState list rich_list indexedLists finite_map
Libs
  pairLib

Overload sccp_rewrite[local] = ``\fn bb idx inst.
  if (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_executable
  then sccp_inst (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_vals inst
  else inst``

Triviality sccp_block_image:
  sccp_function fn = SOME fn' ==>
  fn'.fn_blocks = MAP (\bb. bb with bb_instructions :=
    MAPi (sccp_rewrite fn bb) bb.bb_instructions) fn.fn_blocks
Proof
  rw[sccp_function_def, AllCaseEqs(), analysis_function_transform_def,
     function_map_transform_def] >> simp[] >>
  irule MAP_CONG >> simp[analysis_block_transform_def, passSimulationPropsTheory.flat_mapi_singleton]
QED

Triviality const_subst_var_preimage:
  const_subst_op vals op = Var v <=>
  op = Var v /\ !w. const_lookup vals v <> CL_Const w
Proof
  Cases_on `op` >> simp[const_subst_op_def] >>
  rename1 `const_lookup vals u` >>
  Cases_on `u = v` >> gvs[] >> CASE_TAC >> simp[]
QED

Triviality sccp_rewrite_form:
  fn_inst_wf fn /\ MEM inst (fn_insts fn) ==>
  (sccp_rewrite fn bb idx inst = inst \/
   sccp_rewrite fn bb idx inst =
     inst with inst_operands := MAP (const_subst_op
        (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_vals)
        inst.inst_operands \/
   (inst.inst_opcode = JNZ /\
    ?dst cond t f. inst.inst_operands = [cond; Label t; Label f] /\
      (dst = t \/ dst = f) /\
      sccp_rewrite fn bb idx inst =
      inst with <|inst_opcode := JMP; inst_operands := [Label dst]|>) \/
   ((inst.inst_opcode = ASSERT \/ inst.inst_opcode = ASSERT_UNREACHABLE) /\
    sccp_rewrite fn bb idx inst = mk_nop_inst inst)) /\
  (inst.inst_opcode = PHI ==> sccp_rewrite fn bb idx inst = inst) /\
  (sccp_rewrite fn bb idx inst).inst_outputs = inst.inst_outputs
Proof
  strip_tac >>
  `inst_wf inst` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  qabbrev_tac `lat = df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx` >>
  simp[Abbr `lat`] >>
  qmatch_goalsub_abbrev_tac `if lat.sl_executable then _ else _` >>
  Cases_on `lat.sl_executable` >> simp[] >>
  Cases_on `inst.inst_opcode = PHI` >> simp[sccp_inst_def] >>
  IF_CASES_TAC
  >- (gvs[inst_wf_def, AllCaseEqs(), LENGTH_EQ_NUM_compute] >>
      rename1 `inst.inst_operands = [cond; Label t; Label f]` >>
      Cases_on `const_subst_op lat.sl_vals cond` >>
      simp[const_subst_op_def] >> rw[] >> metis_tac[]) >>
  IF_CASES_TAC >- (
    gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
    rename1 `inst.inst_operands = [op]` >>
    Cases_on `const_subst_op lat.sl_vals op` >>
    simp[mk_nop_inst_def] >> rw[] >> simp[]) >>
  simp[]
QED

Triviality sccp_outputs_map:
  fn_inst_wf fn /\ sccp_function fn = SOME fn' ==>
  MAP (\i. i.inst_outputs) (fn_insts fn') =
  MAP (\i. i.inst_outputs) (fn_insts fn)
Proof
  strip_tac >> drule sccp_block_image >> strip_tac >>
  simp[fn_insts_def, fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >>
  rpt strip_tac >> simp[LIST_EQ_REWRITE, EL_MAP] >>
  rpt strip_tac >>
  mp_tac (Q.INST [`bb` |-> `x`, `idx` |-> `x'`,
                 `inst` |-> `EL x' x.bb_instructions`] sccp_rewrite_form) >>
  simp[] >> metis_tac[MEM_fn_insts, MEM_EL]
QED

Triviality sccp_preserves_ssa_form:
  fn_inst_wf fn /\ ssa_form fn /\ sccp_function fn = SOME fn' ==>
  ssa_form fn'
Proof
  strip_tac >> drule_all sccp_outputs_map >> fs[ssa_form_def]
QED

Triviality sccp_inst_successor:
  fn_inst_wf fn /\ MEM inst (fn_insts fn) /\
  MEM lbl (get_successors (sccp_rewrite fn bb idx inst)) ==>
  MEM lbl (get_successors inst)
Proof
  strip_tac >>
  mp_tac (Q.INST [`inst` |-> `inst`, `fn` |-> `fn`,
           `bb` |-> `bb`, `idx` |-> `idx`] sccp_rewrite_form) >>
  `!vals op. get_label (const_subst_op vals op) = get_label op` by
    (gen_tac >> Cases >> simp[const_subst_op_def, get_label_def] >> CASE_TAC >> simp[get_label_def]) >>
  simp[] >> strip_tac >>
  gvs[get_successors_def, mk_nop_inst_def, is_terminator_def, MAP_MAP_o,
      combinTheory.o_DEF, get_label_def, ETA_AX] >>
  IF_CASES_TAC >> simp[]
QED

Triviality sccp_inst_outputs:
  fn_inst_wf fn /\ MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions ==>
  (sccp_rewrite fn bb idx (EL idx bb.bb_instructions)).inst_outputs =
  (EL idx bb.bb_instructions).inst_outputs
Proof
  strip_tac >>
  `MEM (EL idx bb.bb_instructions) (fn_insts fn)` by metis_tac[MEM_fn_insts, MEM_EL] >>
  mp_tac (Q.INST [`inst` |-> `EL idx bb.bb_instructions`] sccp_rewrite_form) >> simp[]
QED

Triviality sccp_block_successor:
  fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  MEM lbl (bb_succs (bb with bb_instructions :=
    MAPi (sccp_rewrite fn bb) bb.bb_instructions)) ==>
  MEM lbl (bb_succs bb)
Proof
  strip_tac >>
  qabbrev_tac `out = MAPi (sccp_rewrite fn bb) bb.bb_instructions` >>
  `bb.bb_instructions <> [] /\ out <> []` by
    (Cases_on `bb.bb_instructions` >> gvs[Abbr `out`, bb_succs_def]) >>
  `PRE (LENGTH bb.bb_instructions) < LENGTH bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> gvs[]) >>
  `LAST out =
    sccp_rewrite fn bb (PRE (LENGTH bb.bb_instructions)) (LAST bb.bb_instructions)` by
    (qspec_then `out` mp_tac LAST_EL >>
     qspec_then `bb.bb_instructions` mp_tac LAST_EL >>
     simp[Abbr `out`]) >>
  `MEM lbl (get_successors (LAST out))` by
    (Cases_on `out` >> gvs[bb_succs_def]) >>
  `MEM (LAST bb.bb_instructions) (fn_insts fn)` by
    metis_tac[rich_listTheory.LAST_MEM, MEM_fn_insts] >>
  `MEM lbl (get_successors (LAST bb.bb_instructions))` by
    metis_tac[sccp_inst_successor] >>
  Cases_on `bb.bb_instructions` >> gvs[bb_succs_def]
QED

Triviality sccp_edges_subset:
  fn_inst_wf fn /\ sccp_function fn = SOME fn' /\ fn_cfg_edge fn' a b ==>
  fn_cfg_edge fn a b
Proof
  strip_tac >> drule sccp_block_image >> strip_tac >>
  gvs[fn_cfg_edge_def, MEM_MAP] >>
  rename1 `MEM source fn.fn_blocks` >>
  qexists_tac `source` >>
  mp_tac (Q.INST [`fn` |-> `fn`, `bb` |-> `source`, `lbl` |-> `b`]
    sccp_block_successor) >>
  simp[]
QED

Triviality sccp_def_on_all_paths:
  wf_function fn /\ fn_inst_wf fn /\ sccp_function fn = SOME fn' /\
  MEM bb fn.fn_blocks /\
  bb' = (bb with bb_instructions := MAPi (sccp_rewrite fn bb) bb.bb_instructions) /\
  (case use of NONE => T | SOME j => j < LENGTH bb.bb_instructions) /\
  def_on_all_paths fn bb (OPTION_MAP (\j. EL j bb.bb_instructions) use) v ==>
  def_on_all_paths fn' bb'
    (OPTION_MAP (\j. EL j bb'.bb_instructions) use) v
Proof
  strip_tac >>
  `!path. is_fn_path fn' path ==> is_fn_path fn path` by
    (match_mp_tac (GEN_ALL is_fn_path_edge_mono) >> metis_tac[sccp_edges_subset]) >>
  `fn_entry_label fn' = fn_entry_label fn` by
    (qspec_then `fn` mp_tac sccp_fn_entry_label >> simp[sccp_fn_def]) >>
  `!ob. MEM ob fn.fn_blocks ==> MEM (ob with bb_instructions :=
    MAPi (sccp_rewrite fn ob) ob.bb_instructions) fn'.fn_blocks` by
    (drule sccp_block_image >> simp[MEM_MAP] >> metis_tac[]) >>
  gvs[def_on_all_paths_def] >> rpt strip_tac >>
  `is_fn_path fn path` by metis_tac[] >>
  qpat_x_assum `!p. is_fn_path fn p /\ _ ==> _` (qspec_then `path` mp_tac) >>
  simp[] >> strip_tac
  >- (disj1_tac >>
      qexistsl_tac [`k`, `def_bb with bb_instructions :=
        MAPi (sccp_rewrite fn def_bb) def_bb.bb_instructions`] >>
      simp[] >>
      qpat_x_assum `!ob. MEM ob fn.fn_blocks ==> _` (qspec_then `def_bb` mp_tac) >>
      simp[] >> strip_tac >>
      qpat_x_assum `MEM def_inst def_bb.bb_instructions`
        (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      rename1 `n < LENGTH def_bb.bb_instructions` >>
      qexists_tac `sccp_rewrite fn def_bb n (EL n def_bb.bb_instructions)` >>
      conj_tac >- (simp[MEM_MAPi] >> qexists_tac `n` >> simp[]) >>
      drule_all (Q.INST [`idx` |-> `n`] sccp_inst_outputs) >> gvs[MEM_EL] >> metis_tac[]) >>
  disj2_tac >> qexists_tac `i` >>
  simp[] >> conj_tac >- metis_tac[sccp_inst_outputs] >>
  Cases_on `use` >> gvs[] >>
  rpt strip_tac >>
  rename1 `EL j bb.bb_instructions = EL n bb.bb_instructions` >>
  `ALL_DISTINCT (MAP (\inst. inst.inst_id) bb.bb_instructions)` by
    (fs[wf_function_def, fn_inst_ids_distinct_def] >>
     qpat_x_assum `MEM bb fn.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
     gvs[ALL_DISTINCT_APPEND]) >>
  `j = n` by metis_tac[ALL_DISTINCT_EL_IMP, EL_MAP, LENGTH_MAP] >> gvs[] >>
  qexists_tac `j` >> simp[]
QED

Triviality sccp_indexed_old_use:
  fn_inst_wf fn /\
  MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
  i = EL idx bb.bb_instructions /\ i' = sccp_rewrite fn bb idx i ==>
  (i'.inst_opcode = PHI <=> i.inst_opcode = PHI) /\
  (i'.inst_opcode = PHI ==> i' = i) /\
  (!v. MEM (Var v) i'.inst_operands ==> MEM (Var v) i.inst_operands)
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts, MEM_EL] >>
  mp_tac (Q.INST [`inst` |-> `EL idx bb.bb_instructions`,
      `bb` |-> `bb`, `idx` |-> `idx`] sccp_rewrite_form) >>
  simp[] >> strip_tac >>
  gvs[mk_nop_inst_def, MEM_MAP, const_subst_var_preimage]
QED

Theorem sccp_ssa_weak:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  sccp_function fn = SOME fn' ==> ssa_weak fn'
Proof
  strip_tac >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `fn_defs_reach_uses fn` by metis_tac[wf_ssa_defs_reach_uses] >>
  `ssa_weak fn` by metis_tac[wf_ssa_ssa_weak] >>
  drule sccp_block_image >> strip_tac >>
  `!nb ni. MEM nb fn'.fn_blocks /\ MEM ni nb.bb_instructions ==>
    ?bb idx. MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
     nb = (bb with bb_instructions := MAPi (sccp_rewrite fn bb) bb.bb_instructions) /\
     ni = sccp_rewrite fn bb idx (EL idx bb.bb_instructions)` by
    (simp[MEM_MAP, MEM_MAPi, PULL_EXISTS] >> metis_tac[]) >>
  `!bb idx. MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions ==>
    let i = EL idx bb.bb_instructions in
    let ni = sccp_rewrite fn bb idx i in
    (ni.inst_opcode = PHI <=> i.inst_opcode = PHI) /\
    (ni.inst_opcode = PHI ==> ni = i) /\
    (!v. MEM (Var v) ni.inst_operands ==> MEM (Var v) i.inst_operands)` by
    (simp[] >> metis_tac[sccp_indexed_old_use]) >>
  simp[ssa_weak_def] >>
  conj_tac >- metis_tac[sccp_preserves_ssa_form] >>
  conj_tac
  >- (simp[fn_defs_reach_uses_def] >> rpt gen_tac >> strip_tac >>
      rename1 `MEM ni nb.bb_instructions` >>
      `?bb idx. MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
       nb = (bb with bb_instructions := MAPi (sccp_rewrite fn bb) bb.bb_instructions) /\
       ni = sccp_rewrite fn bb idx (EL idx bb.bb_instructions)` by metis_tac[] >>
      gvs[] >> Cases_on `(EL idx bb.bb_instructions).inst_opcode = PHI` >> simp[]
      >- (rpt strip_tac >>
          `?pb. MEM pb fn.fn_blocks /\ pred_bb = (pb with bb_instructions :=
             MAPi (sccp_rewrite fn pb) pb.bb_instructions)` by
            (fs[MEM_MAP] >> metis_tac[]) >>
          gvs[] >>
          `fn_cfg_edge fn pb.bb_label bb.bb_label` by
            (irule sccp_edges_subset >> goal_assum (drule_at Any) >> simp[]) >>
          `MEM (EL idx bb.bb_instructions) bb.bb_instructions` by (simp[MEM_EL] >> qexists_tac `idx` >> simp[]) >>
          `def_on_all_paths fn pb NONE v` by
            (qpat_x_assum `fn_defs_reach_uses fn` mp_tac >>
             simp[fn_defs_reach_uses_def] >>
             disch_then (qspecl_then [`bb`,`EL idx bb.bb_instructions`] mp_tac) >>
             simp[] >> metis_tac[]) >>
          mp_tac (Q.INST [`use` |-> `NONE:num option`, `bb` |-> `pb`,
              `bb'` |-> `pb with bb_instructions :=
                MAPi (sccp_rewrite fn pb) pb.bb_instructions`]
              sccp_def_on_all_paths) >> simp[]) >>
      rpt strip_tac >>
      `def_on_all_paths fn bb (SOME (EL idx bb.bb_instructions)) v` by
        (fs[fn_defs_reach_uses_def] >>
         qpat_x_assum `!bb inst. _ ==> _`
           (qspecl_then [`bb`,`EL idx bb.bb_instructions`] mp_tac) >>
         simp[] >> metis_tac[MEM_EL]) >>
      mp_tac (Q.INST [`use` |-> `SOME idx`,
        `bb'` |-> `bb with bb_instructions :=
              MAPi (sccp_rewrite fn bb) bb.bb_instructions`] sccp_def_on_all_paths) >> simp[]) >>
  `!nb ni. MEM nb fn'.fn_blocks /\ MEM ni nb.bb_instructions /\ ni.inst_opcode = PHI ==>
    ?bb. MEM bb fn.fn_blocks /\ MEM ni bb.bb_instructions /\ nb.bb_label = bb.bb_label` by
    (rpt strip_tac >>
     `?bb idx. MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
         nb = bb with bb_instructions := MAPi (sccp_rewrite fn bb) bb.bb_instructions /\
         ni = sccp_rewrite fn bb idx (EL idx bb.bb_instructions)` by metis_tac[] >>
     gvs[] >> qexists_tac `bb` >> simp[] >>
     `sccp_rewrite fn bb idx (EL idx bb.bb_instructions) = EL idx bb.bb_instructions` by
       metis_tac[] >>
     simp[MEM_EL] >> qexists_tac `idx` >> simp[]) >>
  qpat_x_assum `ssa_weak fn` mp_tac >>
  simp[ssa_weak_def, fn_phis_cover_preds_def] >>
  rpt strip_tac >>
  `MEM bb fn'.fn_blocks` by simp[] >>
  qpat_x_assum `!nb ni. _ ==> ?ob. MEM ob fn.fn_blocks /\ MEM ni ob.bb_instructions /\ _`
    (qspecl_then [`bb`, `inst`] mp_tac) >>
  simp[] >> strip_tac >> gvs[] >> metis_tac[sccp_edges_subset]
QED
