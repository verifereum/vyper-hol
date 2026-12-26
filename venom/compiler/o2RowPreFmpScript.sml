Theory o2RowPreFmp
Ancestors
  o2FnRowCheck o1PassContract o2UnitShapeDefs venomWf venomInst
  venomPassSchedule venomPassDispatcher fmpRestoreCheck cfgWf callLayoutDefs
  phiTransform phiOrigins phiDefs affineFoldingDefs affineFoldingCorrectness
  affineFoldingProofs lowerDloadPtrStatic venomWfProps sorting rich_list list string
  removeUnusedDefs cseDefs availExprDefs passTransform passSharedDefs indexedLists While
  assignElimDefs assignElimStructure assignElimMap assignElimPassProofs
  fmpRestoreEraseProps unitShapeDefs finite_map
  simplifyCfgInvariant simplifyCfgDefs simplifyCfgShape simplifyCfgWfssa
  simplifyCfgPhiRepair o2ScfgDjumpSccpShape o2PassContract venomWeakSsaDefs
  cfgTransform venomFnInstsProofs
  o2ScfgDjumpSccp o2ScfgDjumpSccpLiteral sccpDefs sccpProofsBase sccpConvergence sccpWeakSsa
  dfAnalyzeDefs venomExecProps rtaDefs rtaSupplyProofs irSupply
  makeSsaCurrentProps fmpStepBridge venomFnScheduleRunnerProps
  simplifyCfgCorrectness firstRepeatSimplifyOrigins firstRepeatNonassignOutputs

Triviality restore_definition_from_projection:
  PERM
    (MAP (\i. (i.inst_outputs, if i.inst_opcode = DALLOCA then SOME i else NONE)) ys)
    (MAP (\i. (i.inst_outputs, if i.inst_opcode = DALLOCA then SOME i else NONE)) xs) /\
  FILTER (\i. MEM v i.inst_outputs) xs = [alloc] /\
  alloc.inst_opcode = DALLOCA ==>
  FILTER (\i. MEM v i.inst_outputs) ys = [alloc]
Proof
  strip_tac >>
  drule_then (qspec_then `v:string` mp_tac) (Q.ISPEC `\(p : string list # instruction option). MEM v (FST p)` PERM_FILTER) >>
  simp[FILTER_MAP, combinTheory.o_DEF] >>
  Cases_on `FILTER (\i. MEM v i.inst_outputs) ys` >> simp[] >>
  rpt strip_tac >> gvs[AllCaseEqs()]
QED

Triviality phi_rewrite_pre_fmp:
  transform_inst dfg i = i \/ pre_fmp_opcode (transform_inst dfg i).inst_opcode
Proof
  Cases_on `phi_single_origin dfg i` >>
  simp[transform_inst_def, pre_fmp_opcode_def]
QED

Triviality phi_rewrite_restore_projection:
  (if (transform_inst dfg i).inst_opcode = DALLOCA
   then SOME (transform_inst dfg i) else NONE) =
  (if i.inst_opcode = DALLOCA then SOME i else NONE)
Proof
  Cases_on `phi_single_origin dfg i` >> simp[transform_inst_def] >>
  drule phi_single_origin_is_phi >> simp[is_phi_inst_def]
QED

Triviality affine_rewrite_pre_fmp:
  af_transform_inst dfg vi i = i \/
  (pre_fmp_opcode (af_transform_inst dfg vi i).inst_opcode /\
   (af_transform_inst dfg vi i).inst_opcode <> DALLOCA /\
   i.inst_opcode <> DALLOCA)
Proof
  simp[af_transform_inst_def] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  CASE_TAC >> simp[] >>
  drule_then strip_assume_tac af_rewrite_inst_cases >>
  gvs[pre_fmp_opcode_def]
QED

Theorem o2_phi_elimination_pre_fmp_syntax_ok:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_PhiElimination) unit s f out /\
    pre_fmp_syntax_ok f ==>
    pre_fmp_syntax_ok out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >>
  irule lower_dload_pre_fmp_syntax_transfer >> qexists_tac `f` >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> irule restore_definition_from_projection >> simp[] >> qexists_tac `fn_insts f` >> simp[] >>
      irule phi_transform_function_map_perm >>
      simp[transform_inst_preserves_outputs, phi_rewrite_restore_projection]) >>
  rpt strip_tac >> drule phi_transform_function_inst_mem >>
  strip_tac >> gvs[] >> metis_tac[phi_rewrite_pre_fmp]
QED

Theorem o2_affine_folding_pre_fmp_syntax_ok:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AffineFolding) unit s f out /\
    pre_fmp_syntax_ok f ==>
    pre_fmp_syntax_ok out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >>
  irule lower_dload_pre_fmp_syntax_transfer >> qexists_tac `f` >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> irule restore_definition_from_projection >> simp[] >> qexists_tac `fn_insts f` >> simp[] >>
      `!dfg vi l.
        MAP (\i. (i.inst_outputs, if i.inst_opcode = DALLOCA then SOME i else NONE))
          (MAP (af_transform_inst dfg vi) l) =
        MAP (\i. (i.inst_outputs, if i.inst_opcode = DALLOCA then SOME i else NONE)) l`
        by (Induct_on `l` >> simp[af_transform_inst_outputs] >>
            metis_tac[affine_rewrite_pre_fmp]) >>
      simp[af_transform_function_def, af_transform_block_def, fn_insts_def,
           fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF]) >>
  simp[af_transform_function_def, af_transform_block_def, fn_insts_def,
       fn_insts_blocks_flat, MAP_MAP_o, combinTheory.o_DEF, MEM_FLAT, MEM_MAP] >>
  rpt strip_tac >> gvs[MEM_MAP] >> metis_tac[affine_rewrite_pre_fmp]
QED

Theorem restore_def_from_ssa:
  ssa_form f /\ MEM d (fn_insts f) /\ MEM v d.inst_outputs ==>
  FILTER (\i. MEM v i.inst_outputs) (fn_insts f) = [d]
Proof
  simp[ssa_form_def] >>
  qspec_tac (`fn_insts f`, `xs`) >>
  Induct >> simp[ALL_DISTINCT_APPEND] >> rpt strip_tac >> gvs[]
  >- (simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[MEM_FLAT, MEM_MAP]) >>
  `~MEM v h.inst_outputs` by metis_tac[MEM_FLAT, MEM_MAP] >>
  simp[]
QED

Triviality scfg_pre_fmp_restore_origin:
  pre_fmp_syntax_ok f /\ MEM inst (fn_insts (simplify_cfg_fn f)) /\
  ~pre_fmp_opcode inst.inst_opcode ==>
  MEM inst (fn_insts f) /\ inst.inst_opcode = SETFMP
Proof
  strip_tac >>
  qabbrev_tac `P = \i:instruction. pre_fmp_opcode i.inst_opcode \/
    (i.inst_opcode = SETFMP /\ MEM i (fn_insts f) /\ ?v. i.inst_operands = [Var v])` >>
  `EVERY P (fn_insts f)` by
    (simp[Abbr `P`, EVERY_MEM] >>
     rpt strip_tac >> drule_all pre_fmp_syntax_ok_opcode >>
     strip_tac >> simp[] >>
     drule_all_then strip_assume_tac pre_fmp_syntax_ok_restore >> simp[]) >>
  `EVERY P (fn_insts (simplify_cfg_fn f))` by
    (simp[simplify_cfg_fn_def] >> irule simplify_cfg_fn_with_labels_every >>
     simp[] >> unabbrev_all_tac >> rpt conj_tac >> rpt strip_tac >>
     gvs[fix_phi_inst_def, subst_label_inst_def, update_phi_bypass_def,
         canon_jnz_inst_def, subst_block_labels_inst_def, subst_label_map_inst_def,
         is_block_label_opcode_def, is_terminator_def, pre_fmp_opcode_def,
         subst_label_op_def] >>
     rpt CASE_TAC >> gvs[] >>
     qpat_assum `i.inst_operands = [Var _]` (SUBST1_TAC o SYM) >> simp[]) >>
  fs[EVERY_MEM, Abbr `P`] >> metis_tac[]
QED

Triviality scfg_restore_writer:
  FILTER (\i. MEM v i.inst_outputs) (fn_insts f) = [alloc] /\
  alloc.inst_opcode = DALLOCA /\ alloc.inst_outputs = [v] /\
  MEM d (fn_insts (simplify_cfg_fn f)) /\ MEM v d.inst_outputs ==>
  d.inst_opcode = DALLOCA /\ d.inst_outputs = [v]
Proof
  strip_tac >>
  qabbrev_tac `P = \i:instruction.
    MEM v i.inst_outputs ==> i.inst_opcode = DALLOCA /\ i.inst_outputs = [v]` >>
  `EVERY P (fn_insts f)` by
    (simp[Abbr `P`, EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `FILTER _ (fn_insts f) = [alloc]`
       (mp_tac o Q.AP_TERM `MEM (i:instruction)`) >> simp[MEM_FILTER]) >>
  `EVERY P (fn_insts (simplify_cfg_fn f))` by
    (simp[simplify_cfg_fn_def] >> irule simplify_cfg_fn_with_labels_every >>
     simp[] >> unabbrev_all_tac >> rpt conj_tac >> rpt strip_tac >>
     gvs[subst_label_inst_def, update_phi_bypass_def, canon_jnz_inst_def,
         subst_block_labels_inst_def, subst_label_map_inst_def] >>
     rpt CASE_TAC >> gvs[] >>
     strip_tac >> drule fix_phi_inst_outputs_subset >> strip_tac >> res_tac >>
     simp[fix_phi_inst_def]) >>
  fs[EVERY_MEM, Abbr `P`] >> metis_tac[]
QED

Theorem o2_simplify_cfg_pre_fmp_syntax_ok_defs_reach:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SimplifyCFG) unit s f out /\
    pre_fmp_syntax_ok f /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    simplify_cfg_fn_ok f /\ fn_nonassign_outputs_single_def f ==>
    pre_fmp_syntax_ok out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
   fn_shape_ok_at ShapeO2 f` by fs[o1_fn_shape_at_components] >>
  `out.fpo_function = simplify_cfg_fn f` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp[fn_pass_step_def, execute_configured_fn_pass_def, simplify_cfg_fn_def,
          AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  gvs[] >>
  drule_all_then assume_tac simplify_cfg_preserves_defs_reach_uses_at >>
  drule_then assume_tac simplify_cfg_establishes_all_reachable >>
  `fn_nonassign_outputs_single_def (simplify_cfg_fn f)` by
    (Cases_on `simplify_cfg_fn_with_labels f` >>
     drule_all simplify_cfg_unique_nonassign_defs >> simp[simplify_cfg_fn_def]) >>
  irule pre_fmp_syntax_ok_intro >> rpt strip_tac >>
  rename1 `MEM inst (fn_insts (simplify_cfg_fn f))` >>
  `MEM inst (fn_insts f) /\ inst.inst_opcode = SETFMP` by
    metis_tac[scfg_pre_fmp_restore_origin] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >> simp[] >>
  qpat_assum `MEM inst (fn_insts (simplify_cfg_fn f))`
    (strip_assume_tac o REWRITE_RULE [fn_insts_def, MEM_fn_insts_blocks_iff]) >>
  rename1 `MEM inst bb.bb_instructions` >>
  `fn_reachable (simplify_cfg_fn f) bb.bb_label` by metis_tac[all_reachable_def] >>
  `def_on_all_paths (simplify_cfg_fn f) bb (SOME inst) v` by
    (qpat_x_assum `fn_defs_reach_uses (simplify_cfg_fn f)` mp_tac >>
     simp[fn_defs_reach_uses_def] >>
     disch_then (qspecl_then [`bb`, `inst`] mp_tac) >> simp[]) >>
  drule_all_then strip_assume_tac def_on_all_paths_first_witness >>
  `MEM di (fn_insts (simplify_cfg_fn f))` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `di.inst_opcode = DALLOCA /\ di.inst_outputs = [v]` by
    metis_tac[scfg_restore_writer] >>
  qexists_tac `di` >> simp[] >>
  fs[fn_nonassign_outputs_single_def_filter] >> metis_tac[]
QED

Theorem o2_simplify_cfg_pre_fmp_syntax_ok:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SimplifyCFG) unit s f out /\
    pre_fmp_syntax_ok f /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ssa_weak f ==>
    pre_fmp_syntax_ok out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  irule (Q.SPECL [`rp`, `unit`, `s`, `f`, `out`]
    o2_simplify_cfg_pre_fmp_syntax_ok_defs_reach) >> asm_rewrite_tac [] >>
  `first_block_no_phi f` by fs[o1_fn_shape_at_components] >>
  `simplify_cfg_fn_ok f` by (irule scfg_fn_ok_weak_ssa >> asm_rewrite_tac []) >>
  fs[fn_nonassign_outputs_single_def_filter, ssa_weak_def] >>
  metis_tac[restore_def_from_ssa]
QED

Triviality allocate_writer_kept_by_assign_elimination:
  MEM i (fn_insts f) /\ i.inst_opcode = DALLOCA ==>
  MEM (subst_operands_map (assign_elim_copies f) i) (fn_insts (assign_elim_function f))
Proof
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, pin_block_mem, pin_list_mem, PULL_EXISTS] >>
  rpt strip_tac >>
  `~is_forwardable_assign (phi_used_vars f) i` by
    (strip_tac >> drule_then strip_assume_tac assign_elim_forwardable_shape >> gvs[]) >>
  qexistsl_tac [`bb`, `i`] >> simp[]
QED

Theorem o2_assign_elimination_pre_fmp_syntax_ok:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AssignElimination) unit s f out /\
    pre_fmp_syntax_ok f /\ ssa_form f ==>
    pre_fmp_syntax_ok out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >>
  irule pre_fmp_syntax_ok_intro >> rpt strip_tac >>
  drule assign_elim_output_inst >> strip_tac >>
  rename1 `MEM src (fn_insts f)` >>
  `~pre_fmp_opcode src.inst_opcode` by fs[] >>
  `src.inst_opcode = SETFMP` by metis_tac[pre_fmp_syntax_ok_opcode] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  `MEM alloc (fn_insts f) /\ MEM v alloc.inst_outputs` by
    (qpat_assum `FILTER _ (fn_insts f) = [alloc]`
       (mp_tac o Q.AP_TERM `MEM (alloc:instruction)`) >> simp[MEM_FILTER]) >>
  `v NOTIN FDOM (assign_elim_copy f)` by
    (strip_tac >> fs[assign_elim_copy_domain] >>
     drule_then strip_assume_tac assign_elim_forwardable_shape >>
     rename1 `MEM copy (fn_insts f)` >>
     qpat_assum `FILTER _ (fn_insts f) = [alloc]`
       (mp_tac o Q.AP_TERM `MEM (copy:instruction)`) >> simp[MEM_FILTER] >> strip_tac >> gvs[]) >>
  `FLOOKUP (assign_elim_copies f) v = NONE` by simp[FLOOKUP_DEF] >>
  simp[subst_operands_map_def, subst_op_map_def] >>
  qexists_tac `subst_operands_map (assign_elim_copies f) alloc` >>
  simp[subst_operands_map_def] >>
  irule restore_def_from_ssa >>
  simp[assign_elim_pin_preserves_ssa_form] >>
  drule_all allocate_writer_kept_by_assign_elimination >>
  simp[subst_operands_map_def]
QED

Overload restore_safe_rewrite[local] = ``
  \i j. i = j \/
    (i.inst_opcode <> DALLOCA /\ pre_fmp_opcode j.inst_opcode /\
     !v. MEM v j.inst_outputs ==> MEM v i.inst_outputs)
``

Triviality restore_rewrite_filter:
  !xs ys. LIST_REL restore_safe_rewrite xs ys ==>
  !v. (!i. MEM i xs /\ MEM v i.inst_outputs ==> i.inst_opcode = DALLOCA) ==>
      FILTER (\i. MEM v i.inst_outputs) ys = FILTER (\i. MEM v i.inst_outputs) xs
Proof
  Induct >> Cases_on `ys` >> simp[] >> rpt strip_tac >>
  Cases_on `MEM v h.inst_outputs` >> gvs[] >> metis_tac[]
QED

Triviality restore_rewrite_nonstandard:
  !xs ys. LIST_REL restore_safe_rewrite xs ys ==>
  !i. MEM i ys /\ ~pre_fmp_opcode i.inst_opcode ==> MEM i xs
Proof
  Induct >> Cases_on `ys` >> simp[] >> metis_tac[]
QED

Triviality restore_rewrite_preserves_pre_fmp:
  pre_fmp_syntax_ok f /\ LIST_REL restore_safe_rewrite (fn_insts f) (fn_insts g) ==>
  pre_fmp_syntax_ok g
Proof
  strip_tac >> irule lower_dload_pre_fmp_syntax_transfer >>
  qexists_tac `f` >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      `!d. MEM d (fn_insts f) /\ MEM v d.inst_outputs ==> d.inst_opcode = DALLOCA` by
        (rpt strip_tac >>
         qpat_assum `FILTER _ (fn_insts f) = [alloc]`
           (mp_tac o Q.AP_TERM `MEM (d:instruction)`) >> simp[MEM_FILTER]) >>
      drule restore_rewrite_filter >> disch_then (qspec_then `v` mp_tac) >> simp[]) >>
  metis_tac[restore_rewrite_nonstandard]
QED

Triviality clear_nops_pre_fmp:
  pre_fmp_syntax_ok f ==> pre_fmp_syntax_ok (clear_nops_function f)
Proof
  strip_tac >> irule lower_dload_pre_fmp_syntax_transfer >>
  qexists_tac `f` >> simp[] >>
  `fn_insts (clear_nops_function f) =
    FILTER (\i. i.inst_opcode <> NOP) (fn_insts f)` by
    simp[clear_nops_function_def, clear_nops_block_def, function_map_transform_def,
         fn_insts_def, fn_insts_blocks_flat, FILTER_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  simp[MEM_FILTER] >> rpt strip_tac >>
  simp[FILTER_FILTER] >>
  `!d. MEM d (fn_insts f) /\ MEM v d.inst_outputs ==> d.inst_opcode = DALLOCA` by
    (rpt strip_tac >>
     qpat_assum `FILTER _ (fn_insts f) = [alloc]`
       (mp_tac o Q.AP_TERM `MEM (d:instruction)`) >> simp[MEM_FILTER]) >>
  `FILTER (\d. MEM v d.inst_outputs /\ d.inst_opcode <> NOP) (fn_insts f) =
    FILTER (\d. MEM v d.inst_outputs) (fn_insts f)` by
    (simp[rich_listTheory.FILTER_EQ] >> rpt strip_tac >>
     Cases_on `MEM v d.inst_outputs` >> fs[] >> res_tac >> simp[]) >>
  simp[]
QED

Triviality remove_unused_restore_rewrite:
  restore_safe_rewrite i (remove_unused_inst live i)
Proof
  simp[remove_unused_inst_def, remove_unused_must_preserve_op_def] >>
  rpt IF_CASES_TAC >> gvs[mk_nop_inst_def, pre_fmp_opcode_def]
QED

Triviality restore_rewrite_mapi:
  !xs g. (!k i. restore_safe_rewrite i (g k i)) ==>
         LIST_REL restore_safe_rewrite xs (MAPi g xs)
Proof
  Induct >> simp[MAPi_def]
QED

Triviality remove_unused_single_pass_pre_fmp:
  pre_fmp_syntax_ok f ==> pre_fmp_syntax_ok (remove_unused_single_pass f)
Proof
  strip_tac >> simp[remove_unused_single_pass_def] >> irule clear_nops_pre_fmp >>
  irule restore_rewrite_preserves_pre_fmp >> qexists_tac `f` >> simp[] >>
  simp[fn_insts_def, function_map_transform_def, remove_unused_block_def] >>
  qspec_tac (`f.fn_blocks`, `blocks`) >>
  Induct >> simp[fn_insts_blocks_def, MAPi_def, LIST_REL_APPEND_EQ] >>
  gen_tac >> irule restore_rewrite_mapi >> simp[remove_unused_restore_rewrite]
QED

Triviality cse_inst_restore_rewrite:
  restore_safe_rewrite i (cse_inst cutoff ids dfg snap i)
Proof
  simp[cse_inst_def, avail_nonidempotent_def] >> rpt IF_CASES_TAC >> simp[] >>
  rpt CASE_TAC >> gvs[mk_assign_inst_def, mk_nop_inst_def, pre_fmp_opcode_def]
QED

Triviality cse_pass_pre_fmp:
  pre_fmp_syntax_ok f ==> pre_fmp_syntax_ok (cse_single_pass cutoff f)
Proof
  strip_tac >> Cases_on `avail_analyze f` >> simp[cse_single_pass_def] >>
  irule restore_rewrite_preserves_pre_fmp >> qexists_tac `f` >> simp[] >>
  simp[fn_insts_def, function_map_transform_def, cse_block_transform_def] >>
  qspec_tac (`f.fn_blocks`, `blocks`) >> Induct >> simp[fn_insts_blocks_def] >>
  rpt strip_tac >> simp[LIST_REL_APPEND_EQ, cse_block_transform_def] >>
  simp[LIST_REL_MAP2, LIST_REL_EL_EQN, cse_inst_restore_rewrite]
QED

Theorem o2_remove_unused_pre_fmp_syntax_ok:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_RemoveUnusedVariables) unit s f out /\
    pre_fmp_syntax_ok f ==>
    pre_fmp_syntax_ok out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >> simp[remove_unused_function_def] >>
  Cases_on `remove_unused_iterate f` >> simp[] >>
  qpat_x_assum `remove_unused_iterate _ = _` mp_tac >>
  simp[remove_unused_iterate_def] >> qid_spec_tac `x` >>
  ho_match_mp_tac (GEN_ALL OWHILE_INV_IND) >>
  fs[remove_unused_single_pass_pre_fmp]
QED

Theorem o2_cse_pre_fmp_syntax_ok:
  !n rp unit s f out.
    fn_pass_step rp (CFP_CSE n) unit s f out /\
    pre_fmp_syntax_ok f ==>
    pre_fmp_syntax_ok out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >> simp[cse_function_def] >>
  Cases_on `cse_iterate n f` >> simp[] >>
  qpat_x_assum `cse_iterate _ _ = _` mp_tac >>
  simp[cse_iterate_def] >> qid_spec_tac `x` >>
  ho_match_mp_tac (GEN_ALL OWHILE_INV_IND) >>
  fs[cse_pass_pre_fmp]
QED

Triviality sccp_dalloca_operand:
  wf_function f /\
  (!i. MEM i (fn_insts f) /\ MEM v i.inst_outputs ==>
     i.inst_opcode = DALLOCA /\ i.inst_outputs = [v]) ==>
  const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals (Var v) =
    Var v
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `\lat:sccp_lattice.
     !w. const_lookup lat.sl_vals v <> CL_Const w`] sccp_analysis_property) >>
  simp[sccp_bottom_def, const_lookup_def] >>
  impl_tac
  >- (rpt conj_tac >> rpt gen_tac >> strip_tac
      >- (gvs[GSYM const_lookup_def, const_lookup_sccp_join] >>
          Cases_on `const_lookup a.sl_vals v` >>
          Cases_on `const_lookup b.sl_vals v` >>
          gvs[const_meet_def, AllCaseEqs()])
      >- (simp[sccp_edge_transfer_def] >> IF_CASES_TAC >>
          simp[sccp_bottom_def] >>
          qmatch_goalsub_abbrev_tac `FLOOKUP (sccp_eval_phis_for_edge _ _ ins _).sl_vals v` >>
          `FLOOKUP (sccp_eval_phis_for_edge x a.sl_vals ins
                     (a with sl_targets := FEMPTY)).sl_vals v = FLOOKUP a.sl_vals v` suffices_by simp[] >>
          mp_tac (Q.SPECL [`ins`, `x`, `a.sl_vals`, `a with sl_targets := FEMPTY`, `v`]
            sccp_eval_phis_preserves_non_phi) >> simp[Abbr `ins`] >>
          disch_then irule >>
          Cases_on `lookup_block y f.fn_blocks` >> simp[] >>
          rpt strip_tac >>
          `MEM inst (fn_insts f)` by metis_tac[lookup_block_MEM, MEM_fn_insts] >>
          res_tac >> gvs[]) >>
      Cases_on `MEM v i.inst_outputs`
      >- (res_tac >>
          Cases_on `a.sl_executable` >>
          simp[sccp_transfer_inst_def, is_terminator_def, is_sccp_foldable_def,
               FLOOKUP_UPDATE]) >>
      simp[sccp_transfer_non_output_flookup]) >>
  disch_then (qspecl_then [`b`, `n`] mp_tac) >>
  simp[const_subst_op_def, const_lookup_def] >>
  CASE_TAC >> simp[] >> Cases_on `x` >> simp[]
QED

Overload sccp_inst_at[local] = ``\f b n i.
  if (df_at sccp_bottom (sccp_df_analyze f) b n).sl_executable then
    sccp_inst (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals i
  else i``

Triviality sccp_inst_images:
  sccp_function f = SOME g ==>
  (!j. MEM j (fn_insts g) ==>
       ?b n i. MEM i (fn_insts f) /\ j = sccp_inst_at f b n i) /\
  (!i. MEM i (fn_insts f) ==>
       ?b n. MEM (sccp_inst_at f b n i) (fn_insts g))
Proof
  strip_tac >> drule scfg_sccp_blocks >> strip_tac >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, MEM_MAP, scfg_sccp_block_image,
       MEM_MAPi, PULL_EXISTS] >>
  conj_tac
  >- (rpt strip_tac >> rename1 `n < LENGTH bb.bb_instructions` >>
      qexistsl_tac [`bb.bb_label`, `n`, `EL n bb.bb_instructions`, `bb`] >>
      simp[EL_MEM]) >>
  rpt strip_tac >> rename1 `MEM i bb.bb_instructions` >>
  qpat_x_assum `MEM i bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `n < LENGTH bb.bb_instructions` >>
  qexistsl_tac [`bb.bb_label`, `n`, `bb`, `n`] >> simp[]
QED

Theorem o2_sccp_pre_fmp_syntax_ok:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SCCP) unit s f out /\
    pre_fmp_syntax_ok f /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    wf_ssa f ==>
    pre_fmp_syntax_ok out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> rename1 `sccp_function f = SOME g` >>
  `wf_function f /\ fn_inst_wf f` by fs[o1_fn_shape_at_def] >>
  `ssa_form g` by metis_tac[sccp_ssa_weak, ssa_weak_def] >>
  drule sccp_inst_images >> strip_tac >>
  `!i. MEM i (fn_insts f) ==> inst_wf i` by
    (fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  irule pre_fmp_syntax_ok_intro >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM j (fn_insts g)` >>
  qpat_x_assum `!j. MEM j (fn_insts g) ==> _`
    (mp_tac o Q.SPEC `j`) >> simp[] >> strip_tac >>
  rename1 `j = sccp_inst_at f b n i` >>
  `~pre_fmp_opcode i.inst_opcode /\ j.inst_opcode = i.inst_opcode` by
    (mp_tac (Q.INST [`i` |-> `i`, `f` |-> `f`, `b` |-> `b`, `n` |-> `n`]
       scfg_sccp_inst_form) >> simp[] >> strip_tac >>
     gvs[pre_fmp_opcode_def, mk_nop_inst_def]) >>
  `i.inst_opcode = SETFMP` by (drule_all pre_fmp_syntax_ok_opcode >> simp[]) >>
  drule_all_then strip_assume_tac pre_fmp_syntax_ok_restore >>
  `!d. MEM d (fn_insts f) /\ MEM v d.inst_outputs ==> d = alloc` by
    (rpt strip_tac >> qpat_x_assum `FILTER _ _ = [alloc]`
       (mp_tac o AP_TERM (Term `MEM (d:instruction)`)) >> simp[MEM_FILTER]) >>
  `const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals (Var v) =
     Var v` by (irule sccp_dalloca_operand >> simp[] >> metis_tac[]) >>
  `j = i` by
    (mp_tac (Q.INST [`i` |-> `i`, `f` |-> `f`, `b` |-> `b`, `n` |-> `n`]
       scfg_sccp_inst_form) >>
     simp[] >> strip_tac >> gvs[instruction_component_equality]) >>
  simp[] >>
  `MEM alloc (fn_insts f)` by
    (qpat_x_assum `FILTER _ _ = [alloc]`
       (mp_tac o AP_TERM (Term `MEM (alloc:instruction)`)) >> simp[MEM_FILTER]) >>
  qpat_x_assum `!i. MEM i (fn_insts f) ==> ?b n. _`
    (mp_tac o Q.SPEC `alloc`) >> simp[] >> strip_tac >>
  qexists_tac `sccp_inst_at f b' n' alloc` >>
  mp_tac (Q.INST [`i` |-> `alloc`, `f` |-> `f`, `b` |-> `b'`, `n` |-> `n'`]
    scfg_sccp_inst_form) >> simp[] >> strip_tac >> gvs[] >>
  irule restore_def_from_ssa >> simp[]
QED

Overload fmp_relevant[local] = ``\i.
  i.inst_opcode = DALLOCA \/ ~pre_fmp_opcode i.inst_opcode``

Triviality rta_insts_fmp_projection:
  rta_transform_insts_supply l s xs = (ys,t) ==>
  FILTER fmp_relevant ys = FILTER fmp_relevant xs
Proof
  qspec_then `xs` strip_assume_tac SNOC_CASES >>
  gvs[rta_transform_insts_supply_def, SNOC_APPEND, REVERSE_APPEND] >>
  Cases_on `rta_transform_inst_supply l s x` >> simp[] >>
  strip_tac >> gvs[] >>
  drule rta_transform_inst_supply_cases >> strip_tac >>
  gvs[FILTER_APPEND, pre_fmp_opcode_def, mk_iszero_inst_def,
      mk_assert_inst_def, mk_jmp_inst_def]
QED

Triviality rta_replace_fmp_projection:
  ALL_DISTINCT (MAP (\b. b.bb_label) bbs) /\
  lookup_block l bbs = SOME bb /\ FILTER fmp_relevant xs =
      FILTER fmp_relevant bb.bb_instructions ==>
  MAP (FILTER fmp_relevant o (\b. b.bb_instructions))
    (replace_block l (bb with bb_instructions := xs) bbs) =
  MAP (FILTER fmp_relevant o (\b. b.bb_instructions)) bbs
Proof
  strip_tac >> simp[replace_block_def, MAP_MAP_o] >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[] >>
  `lookup_block l bbs = SOME x` by
    (irule MEM_lookup_block >> simp[]) >>
  gvs[]
QED

Overload rta_fmp_projection[local] = ``\bbs.
  MAP (FILTER fmp_relevant o (\b. b.bb_instructions)) bbs``

Triviality rta_fold_fmp_projection:
  ALL_DISTINCT (MAP (\b. b.bb_label) bbs) ==>
  ALL_DISTINCT (MAP (\b. b.bb_label)
    (FST (FOLDL (\(current,sp) pred.
      case lookup_block pred current of
        NONE => (current,sp)
      | SOME bb =>
          (\(insts,sp').
             if insts = bb.bb_instructions then (current,sp')
             else (replace_block pred (bb with bb_instructions := insts) current,sp'))
            (rta_transform_insts_supply lbl sp bb.bb_instructions))
      (bbs,s) pred_list))) /\
  rta_fmp_projection (FST (FOLDL (\(current,sp) pred.
      case lookup_block pred current of
        NONE => (current,sp)
      | SOME bb =>
          (\(insts,sp').
             if insts = bb.bb_instructions then (current,sp')
             else (replace_block pred (bb with bb_instructions := insts) current,sp'))
            (rta_transform_insts_supply lbl sp bb.bb_instructions))
      (bbs,s) pred_list)) = rta_fmp_projection bbs
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `FOLDL inner (bbs,s) pred_list` >>
  qspecl_then [`\acc. ALL_DISTINCT (MAP (\b. b.bb_label) (FST acc)) /\
     rta_fmp_projection (FST acc) = rta_fmp_projection bbs`,
     `inner`, `inner`, `pred_list`, `(bbs,s)`] mp_tac FOLDL_CONG_invariant >>
  simp[] >> disch_then irule >> simp[Abbr `inner`] >>
  rpt gen_tac >> strip_tac >> PairCases_on `a` >> gvs[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  pairarg_tac >> gvs[] >> IF_CASES_TAC >> gvs[] >>
  rename1 `lookup_block label _ = SOME bb` >>
  `bb.bb_label = label` by metis_tac[lookup_block_label] >>
  simp[replace_block_labels_selector] >>
  metis_tac[rta_insts_fmp_projection, rta_replace_fmp_projection]
QED

Triviality rta_blocks_fmp_projection:
  ALL_DISTINCT (MAP (\b. b.bb_label) bbs) ==>
  rta_fmp_projection (FST (rta_transform_blocks_supply f s bbs)) =
  rta_fmp_projection bbs
Proof
  strip_tac >> Cases_on `FILTER is_simple_revert_block f.fn_blocks` >>
  simp[rta_transform_blocks_supply_def, Excl "FOLDL"] >>
  qmatch_goalsub_abbrev_tac `FOLDL outer (bbs,s) (h::t)` >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) (FST (FOLDL outer (bbs,s) (h::t)))) /\
   rta_fmp_projection (FST (FOLDL outer (bbs,s) (h::t))) = rta_fmp_projection bbs`
    suffices_by simp[] >>
  qspecl_then [`\acc. ALL_DISTINCT (MAP (\b. b.bb_label) (FST acc)) /\
     rta_fmp_projection (FST acc) = rta_fmp_projection bbs`,
     `outer`, `outer`, `h::t`, `(bbs,s)`] mp_tac FOLDL_CONG_invariant >>
  simp[] >> disch_then irule >> simp[Abbr `outer`] >>
  rpt gen_tac >> strip_tac >> PairCases_on `a` >> gvs[] >>
  drule rta_fold_fmp_projection >> simp[]
QED

Theorem o2_revert_to_assert_pre_fmp_syntax_ok:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_RevertToAssert) unit s f out /\
    pre_fmp_syntax_ok f /\ o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ssa_form f ==>
    pre_fmp_syntax_ok out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  rename1 `rta_transform_function_supply s f = (g,t)` >>
  `ALL_DISTINCT (fn_labels f)` by fs[o1_fn_shape_at_def, wf_function_def] >>
  `ir_supply_covers_fn s f` by metis_tac[ir_supply_covers_unit_member, lookup_unique_function_member] >>
  `ssa_form g` by
    (mp_tac (Q.SPECL [`s`, `f`] rta_transform_function_supply_ssa_form) >> simp[]) >>
  `FILTER fmp_relevant (fn_insts g) = FILTER fmp_relevant (fn_insts f)` by
    (pop_assum kall_tac >>
     gvs[rta_transform_function_supply_def, AllCaseEqs()] >>
     qspecl_then [`f`, `s`, `f.fn_blocks`] mp_tac
       (Q.GENL [`f`, `s`, `bbs`] rta_blocks_fmp_projection) >>
     simp[fn_insts_def, fn_insts_blocks_flat, FILTER_FLAT, GSYM fn_labels_def,
          MAP_MAP_o, combinTheory.o_DEF]) >>
  `!i. fmp_relevant i ==> (MEM i (fn_insts g) <=> MEM i (fn_insts f))` by
    (rpt strip_tac >> qpat_x_assum `FILTER _ _ = FILTER _ _`
       (mp_tac o AP_TERM (Term `MEM (i:instruction)`)) >> simp[MEM_FILTER]) >>
  irule lower_dload_pre_fmp_syntax_transfer >> qexists_tac `f` >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> irule restore_def_from_ssa >> simp[] >>
      qpat_x_assum `FILTER _ _ = [alloc]`
        (mp_tac o AP_TERM (Term `MEM (alloc:instruction)`)) >>
      simp[MEM_FILTER]) >>
  metis_tac[]
QED
