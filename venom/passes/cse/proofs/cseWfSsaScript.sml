Theory cseWfSsa
Ancestors
  cseDefs cseExecutionProps cseSsaProps cseTransformProps cfgDefs cfgWf
  venomInst venomWf venomWfProps venomExecProofs passSharedDefs passSharedProps
  list rich_list While

Theorem cse_ssa_from_reachable[local]:
  wf_function func /\ all_reachable func /\ cse_reachable_wf_ssa func ==>
  wf_ssa func
Proof
  simp[all_reachable_def, cse_reachable_wf_ssa_def,
       wf_ssa_def, def_dominates_uses_def] >>
  metis_tac[fn_reachable_in_cfg_dfs_pre]
QED

Theorem cse_iterate_ssa[local]:
  wf_function func /\ fn_inst_wf func /\ wf_ssa func /\ all_reachable func /\
  cse_iterate cutoff func = SOME result ==>
  wf_function result /\ fn_inst_wf result /\ wf_ssa result
Proof
  rpt strip_tac >>
  qabbrev_tac `P = \g.
    wf_function g /\ fn_inst_wf g /\ all_reachable g /\ cse_reachable_wf_ssa g` >>
  `P func` by simp[Abbr `P`, wf_ssa_imp_cse_reachable_wf_ssa] >>
  `!g. P g ==> P (cse_single_pass cutoff g)` by (
    simp[Abbr `P`] >> rpt strip_tac >>
    simp[cse_single_pass_preserves_wf_function,
         cse_single_pass_preserves_fn_inst_wf,
         cse_single_pass_preserves_cse_reachable_wf_ssa] >>
    qpat_x_assum `all_reachable g` mp_tac >>
    simp[all_reachable_def, cse_single_pass_cfg] >>
    Cases_on `avail_analyze g` >>
    simp[cse_single_pass_def, passTransformTheory.function_map_transform_def,
         MEM_MAP, cse_block_label, PULL_EXISTS]) >>
  `P result` by (
    qspecl_then [`\g. (cse_single_pass cutoff g).fn_blocks <> g.fn_blocks`,
                 `cse_single_pass cutoff`, `func`] mp_tac
      (OWHILE_INV_IND |> INST_TYPE [alpha |-> ``:ir_function``]
                     |> Q.INST [`P` |-> `P`]) >>
    simp[GSYM cse_iterate_def]) >>
  fs[Abbr `P`] >>
  metis_tac[cse_ssa_from_reachable]
QED

Theorem clear_nops_cfg[local]:
  wf_function func ==>
  fn_cfg_edge (clear_nops_function func) = fn_cfg_edge func /\
  fn_dominates (clear_nops_function func) = fn_dominates func
Proof
  strip_tac >>
  `fn_cfg_edge (clear_nops_function func) = fn_cfg_edge func` by (
    `!bb. MEM bb func.fn_blocks ==>
          bb_succs (clear_nops_block bb) = bb_succs bb` by
      metis_tac[clear_nops_succs, wf_function_def] >>
    simp[FUN_EQ_THM, fn_cfg_edge_def, clear_nops_function_def,
         MEM_MAP, PULL_EXISTS] >>
    rpt gen_tac >> eq_tac >> strip_tac >>
    rename1 `MEM bb func.fn_blocks` >>
    first_x_assum drule >> strip_tac >>
    qexists_tac `bb` >> fs[clear_nops_block_def]) >>
  `!path. is_fn_path (clear_nops_function func) path = is_fn_path func path` by (
    Induct >> simp[is_fn_path_def] >>
    gen_tac >> Cases_on `path` >> fs[is_fn_path_def]) >>
  simp[FUN_EQ_THM, fn_dominates_def, fn_reachable_def,
       clear_nops_preserves_entry_label]
QED

Theorem clear_nops_def_available[local]:
  !func bb use v.
    wf_function func /\ fn_inst_wf func /\ MEM bb func.fn_blocks /\
    (case use of NONE => T | SOME i => i.inst_opcode <> NOP) /\
    def_available_at func bb use v ==>
    def_available_at (clear_nops_function func) (clear_nops_block bb) use v
Proof
  simp[def_available_at_def, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM v def_inst.inst_outputs` >>
  rename1 `MEM def_inst def_bb.bb_instructions` >>
  `inst_wf def_inst` by metis_tac[fn_inst_wf_def] >>
  `def_inst.inst_opcode <> NOP` by (strip_tac >> fs[inst_wf_def]) >>
  qexistsl_tac [`clear_nops_block def_bb`, `def_inst`] >>
  `MEM (clear_nops_block def_bb) (clear_nops_function func).fn_blocks` by
    (simp[clear_nops_function_def, MEM_MAP] >> metis_tac[]) >>
  `fn_dominates (clear_nops_function func) = fn_dominates func` by
    metis_tac[clear_nops_cfg] >>
  simp[clear_nops_block_def, MEM_FILTER] >> strip_tac >>
  `def_bb.bb_label = bb.bb_label` by (
    pop_assum (mp_tac o AP_TERM ``\b:basic_block. b.bb_label``) >> simp[]) >>
  `def_bb = bb` by (
    qspecl_then [`func`, `def_bb`] mp_tac wf_lookup_block >>
    qspecl_then [`func`, `bb`] mp_tac wf_lookup_block >>
    simp[] >> metis_tac[]) >>
  gvs[] >> Cases_on `use` >> gvs[] >>
  drule_all EL_SPLIT_2 >>
  disch_then (qx_choose_then `l1` (qx_choose_then `l2`
    (qx_choose_then `l3` assume_tac))) >>
  qpat_x_assum `bb.bb_instructions = _` (assume_tac o
    SIMP_RULE (srw_ss()) [FILTER_APPEND_DISTRIB] o
    AP_TERM ``FILTER (\i:instruction. i.inst_opcode <> NOP)``) >>
  simp[FILTER_APPEND_DISTRIB] >>
  qexistsl_tac [`LENGTH (FILTER (\i. i.inst_opcode <> NOP) l1)`,
    `LENGTH (FILTER (\i. i.inst_opcode <> NOP) l1) +
      SUC (LENGTH (FILTER (\i. i.inst_opcode <> NOP) l2))`] >>
  simp[EL_APPEND, arithmeticTheory.ADD1]
QED

Theorem clear_nops_preserves_wf_ssa[local]:
  wf_function func /\ fn_inst_wf func /\ wf_ssa func ==>
  wf_ssa (clear_nops_function func)
Proof
  strip_tac >>
  fs[wf_ssa_def] >>
  simp[clear_nops_function_preserves_ssa, def_dominates_uses_def] >>
  simp[clear_nops_function_def, MEM_MAP, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM bb func.fn_blocks` >>
  `MEM inst bb.bb_instructions /\ inst.inst_opcode <> NOP` by
    fs[clear_nops_block_def, MEM_FILTER] >>
  qpat_assum `def_dominates_uses func` (mp_tac o
    Q.SPECL [`bb`, `inst`] o REWRITE_RULE [def_dominates_uses_def]) >>
  Cases_on `inst.inst_opcode = PHI` >> simp[GSYM clear_nops_function_def]
  >- (
    `fn_cfg_edge (clear_nops_function func) = fn_cfg_edge func` by
      metis_tac[clear_nops_cfg] >>
    simp[phi_edge_uses_wf_def, clear_nops_block_def] >>
    strip_tac >> simp[] >> rpt strip_tac >>
    first_x_assum drule >> strip_tac >>
    `MEM (clear_nops_block pred_bb) (clear_nops_function func).fn_blocks` by
      (simp[clear_nops_function_def, MEM_MAP] >> metis_tac[]) >>
    `def_available_at (clear_nops_function func) (clear_nops_block pred_bb)
       NONE v` by (irule clear_nops_def_available >> simp[]) >>
    qexists_tac `clear_nops_block pred_bb` >>
    simp[clear_nops_block_def] >> qexists_tac `(pred,v)` >> simp[]) >>
  rpt strip_tac >> irule clear_nops_def_available >> simp[]
QED

Theorem cse_preserves_wf_ssa:
  !cutoff func.
    wf_function func /\ fn_inst_wf func /\ wf_ssa func /\ all_reachable func ==>
    wf_ssa (cse_function cutoff func)
Proof
  rpt strip_tac >>
  Cases_on `cse_iterate cutoff func` >> simp[cse_function_def] >>
  metis_tac[cse_iterate_ssa, clear_nops_preserves_wf_ssa]
QED
