Theory o2RowPseudos
Ancestors
  o2PassContract o1PassContract venomPassDispatcher venomFnScheduleRunner
  venomWf venomWfProps venomInst callLayoutDefs list indexedLists
  makeSsaDefs makeSsaOrder phiTransform phiElimCorrectness phiDefs
  sccpDefs passTransform passSharedDefs assignElimDefs
  affineFoldingDefs affineFoldingProofs dfAnalyzeDefs
  removeUnusedDefs While rich_list
  branchOptDefs assertCombinerDefs acSupplyProofs irSupply
  mmWfProofs cseDefs cseTransformProps cseSourceProps finite_map option unitShapeDefs
  mmTransform mmTransformSupply mmScan mmSupplySsaProofs mmSupplyWfProofs
  mmSupplyWalkWfProofs venomFnInstsProofs ctxLookupAgreeHelpers mmLocalStructureProofs mmLocalPrefix mmDfgProofs dfgAnalysisProps venomInstIdsProps sorting
  fmpStepContract[qualified,ignore_grammar] doSwapSim[qualified,ignore_grammar]
  o1MakeSsaFormats makeSsaCurrentProps
  o1MakeSsaRows o1MakeSsaFrontier o1ContractMakeSsaSrcOpcodes simplifyCfgStruct simplifyCfgDefs
  algebraicOptDefs algebraicOptShapeProofs algebraicOptMainShapeProofs
  algebraicOptCmpCoherenceProofs algebraicOptCmpScanProofs pair alist venomFnScheduleRunnerProps fmpStepBridge

val _ = hide "emit";

Overload prefix_rewrite[local] = ``
  \i js.
    EVERY (\j. is_pseudo j.inst_opcode <=> is_pseudo i.inst_opcode) js /\
    (if is_param_opcode i.inst_opcode then
       ?j. js = [j] /\ j.inst_opcode = i.inst_opcode /\
           (!k. param_inst_at k i ==> param_inst_at k j)
     else no_param_insts js)``

Theorem prefix_rewrite_no_params:
  !xs chunks. LIST_REL prefix_rewrite xs chunks /\ no_param_insts xs ==>
  no_param_insts (FLAT chunks)
Proof
  Induct >- simp[no_param_insts_def] >>
  gen_tac >> Cases >> simp[no_param_insts_def, EVERY_APPEND] >>
  strip_tac >> fs[no_param_insts_def]
QED

Triviality prefix_rewrite_pseudos:
  !p xs chunks. LIST_REL prefix_rewrite xs chunks /\
  EVERY (\i. is_pseudo i.inst_opcode = p) xs ==>
  EVERY (\i. is_pseudo i.inst_opcode = p) (FLAT chunks)
Proof
  gen_tac >> Induct >- simp[] >>
  gen_tac >> Cases >> simp[EVERY_APPEND] >> strip_tac >> fs[]
QED

Theorem prefix_rewrite_canonical:
  !xs chunks k. LIST_REL prefix_rewrite xs chunks ==>
  (canonical_entry_params_from k xs ==> canonical_entry_params_from k (FLAT chunks)) /\
  (canonical_after_fmp k xs ==> canonical_after_fmp k (FLAT chunks))
Proof
  Induct >- simp[] >>
  qx_gen_tac `i` >> Cases >- simp[] >>
  qx_gen_tac `k` >> simp[] >> strip_tac >>
  `!ys. no_param_insts ys ==>
        canonical_entry_params_from k ys /\ canonical_after_fmp k ys` by
    (Cases >> simp[no_param_insts_def, canonical_entry_params_from_def,
                   canonical_after_fmp_def, is_param_opcode_iff]) >>
  `no_param_insts xs ==> no_param_insts (FLAT t)` by metis_tac[prefix_rewrite_no_params] >>
  Cases_on `is_param_opcode i.inst_opcode`
  >- (strip_assume_tac (REWRITE_RULE [is_param_opcode_iff]
          (ASSUME ``is_param_opcode i.inst_opcode``)) >>
      gvs[canonical_entry_params_from_def, canonical_after_fmp_def,
          no_param_insts_def, is_param_opcode_iff] >>
      metis_tac[]) >>
  `no_param_insts xs ==> no_param_insts (h ++ FLAT t)` by
    (strip_tac >> `no_param_insts (FLAT t)` by metis_tac[prefix_rewrite_no_params] >>
     fs[no_param_insts_def, EVERY_APPEND]) >>
  gvs[no_param_insts_def, canonical_entry_params_from_def, canonical_after_fmp_def,
      is_param_opcode_iff] >>
  metis_tac[]
QED

Overload block_prefix_rewrite[local] = ``
  \a b. ?chunks. b.bb_instructions = FLAT chunks /\
                 LIST_REL prefix_rewrite a.bb_instructions chunks``

Triviality prefix_rewrite_user_count_one:
  prefix_rewrite i js ==>
  LENGTH (FILTER (\j. j.inst_opcode = PARAM) js) =
  LENGTH (FILTER (\j. j.inst_opcode = PARAM) [i])
Proof
  Cases_on `is_param_opcode i.inst_opcode` >> simp[] >> rpt strip_tac >>
  gvs[is_param_opcode_iff, no_param_insts_def, EVERY_MEM, FILTER_EQ_NIL]
QED

Triviality prefix_rewrite_user_count:
  !xs chunks. LIST_REL prefix_rewrite xs chunks ==>
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) (FLAT chunks)) =
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) xs)
Proof
  Induct >- simp[] >> gen_tac >> Cases >> simp[FILTER_APPEND] >>
  rpt strip_tac >> imp_res_tac prefix_rewrite_user_count_one >> gvs[] >>
  Cases_on `h.inst_opcode = PARAM` >> simp[]
QED

Theorem block_prefix_rewrite_user_count:
  LIST_REL block_prefix_rewrite f.fn_blocks g.fn_blocks ==>
  LENGTH (fn_user_param_insts g) = LENGTH (fn_user_param_insts f)
Proof
  Cases_on `f.fn_blocks` >> Cases_on `g.fn_blocks` >>
  simp[fn_user_param_insts_def, fn_entry_insts_def, entry_block_def] >>
  rpt strip_tac >> drule_then assume_tac prefix_rewrite_user_count >> simp[]
QED

Triviality block_prefix_rewrite_pseudos:
  block_prefix_rewrite a b /\ pseudos_prefix a ==> pseudos_prefix b
Proof
  simp[pseudos_prefix_split] >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `LIST_REL _ (ps ++ rs) _`
    (strip_assume_tac o REWRITE_RULE [LIST_REL_SPLIT1]) >> gvs[] >>
  qexistsl_tac [`FLAT ys1`, `FLAT ys2`] >>
  qspecl_then [`T`, `ps`, `ys1`] mp_tac prefix_rewrite_pseudos >>
  qspecl_then [`F`, `rs`, `ys2`] mp_tac prefix_rewrite_pseudos >> simp[]
QED

Triviality block_prefix_rewrite_rows:
  LIST_REL block_prefix_rewrite f.fn_blocks g.fn_blocks ==>
  (fn_pseudos_prefix f ==> fn_pseudos_prefix g) /\
  (canonical_param_prefix f ==> canonical_param_prefix g) /\
  (EVERY (\b. no_param_insts b.bb_instructions) (TL f.fn_blocks) ==>
   EVERY (\b. no_param_insts b.bb_instructions) (TL g.fn_blocks))
Proof
  `!xs ys. LIST_REL block_prefix_rewrite xs ys ==>
    (EVERY pseudos_prefix xs ==> EVERY pseudos_prefix ys) /\
    (EVERY (\b. no_param_insts b.bb_instructions) xs ==>
     EVERY (\b. no_param_insts b.bb_instructions) ys)` by
    (Induct >- simp[] >> gen_tac >> Cases >> simp[] >>
     metis_tac[block_prefix_rewrite_pseudos, prefix_rewrite_no_params]) >>
  Cases_on `f.fn_blocks` >> Cases_on `g.fn_blocks` >>
  simp[fn_pseudos_prefix_def, GSYM EVERY_MEM, canonical_param_prefix_def] >>
  metis_tac[block_prefix_rewrite_pseudos, prefix_rewrite_canonical]
QED

Theorem o2_make_ssa_pseudos_prefix:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_MakeSSA) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f ==>
    fn_pseudos_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       o1_fn_shape_at_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  `?entry. fn_entry_label f = SOME entry` by
    (Cases_on `f.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def, wf_function_def, fn_has_entry_def]) >>
  gvs[make_ssa_current_fn_def] >> pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  simp[fn_pseudos_prefix_def, MEM_MAP, PULL_EXISTS, make_ssa_order_block_pseudos_prefix]
QED

Theorem assign_elim_prefix_rewrite:
  LIST_REL block_prefix_rewrite f.fn_blocks (assign_elim_function f).fn_blocks
Proof
  simp[assign_elim_function_def, function_map_transform_def, LIST_REL_EL_EQN, EL_MAP] >>
  rpt strip_tac >>
  qexists_tac `MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
              (EL n f.fn_blocks).bb_instructions` >>
  simp[LIST_REL_EL_EQN, EL_MAP, assign_elim_inst_def] >>
  qx_gen_tac `instr_idx` >> strip_tac >>
  qmatch_goalsub_abbrev_tac `is_forwardable_assign _ ins` >>
  Cases_on `is_forwardable_assign (phi_used_vars f) ins`
  >- (`ins.inst_opcode = ASSIGN` by fs[is_forwardable_assign_def] >>
      simp[no_param_insts_def, is_param_opcode_iff]) >>
  Cases_on `ins.inst_opcode = PHI` >>
  gvs[no_param_insts_def, is_param_opcode_iff, subst_operands_map_def] >>
  rw[param_inst_at_def, subst_op_map_def] >> gvs[subst_op_map_def]
QED

Theorem o2_assign_elimination_pseudos_prefix:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AssignElimination) unit s f out /\
    fn_pseudos_prefix f ==>
    fn_pseudos_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, assign_elim_prefix_rewrite]
QED

Theorem o2_assign_elimination_canonical_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AssignElimination) unit s f out /\
    canonical_param_prefix f ==>
    canonical_param_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, assign_elim_prefix_rewrite]
QED

Theorem o2_assign_elimination_no_late_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AssignElimination) unit s f out /\
    EVERY (\b. no_param_insts b.bb_instructions) (TL f.fn_blocks) ==>
    EVERY (\b. no_param_insts b.bb_instructions) (TL out.fpo_function.fn_blocks)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, assign_elim_prefix_rewrite]
QED

Triviality sccp_inst_prefix_rewrite:
  prefix_rewrite i [sccp_inst st i]
Proof
  Cases_on `is_param_opcode i.inst_opcode`
  >- (fs[is_param_opcode_iff, sccp_inst_def, param_inst_at_def,
         const_subst_op_def] >> rw[] >> gvs[const_subst_op_def]) >>
  Cases_on `i.inst_opcode = PHI` >>
  simp[sccp_inst_def, no_param_insts_def, is_param_opcode_iff] >>
  IF_CASES_TAC >> gvs[is_pseudo_def, is_param_opcode_iff, no_param_insts_def] >>
  rpt CASE_TAC >> gvs[is_pseudo_def, is_param_opcode_iff, no_param_insts_def,
                     mk_nop_inst_def]
QED

Theorem sccp_prefix_rewrite:
  sccp_function f = SOME g ==> LIST_REL block_prefix_rewrite f.fn_blocks g.fn_blocks
Proof
  simp[sccp_function_def, AllCaseEqs(), analysis_function_transform_def,
       function_map_transform_def, LIST_REL_EL_EQN, EL_MAP] >>
  rpt strip_tac >> gvs[EL_MAP, analysis_block_transform_def] >>
  qmatch_goalsub_abbrev_tac `FLAT groups` >> qexists_tac `groups` >>
  simp[Abbr `groups`, LIST_REL_EL_EQN, EL_MAPi] >>
  gen_tac >> strip_tac >> IF_CASES_TAC
  >- irule (SIMP_RULE (srw_ss()) [] sccp_inst_prefix_rewrite) >>
  simp[no_param_insts_def]
QED

Theorem o2_sccp_pseudos_prefix:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SCCP) unit s f out /\
    fn_pseudos_prefix f ==>
    fn_pseudos_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, sccp_prefix_rewrite]
QED

Theorem o2_sccp_canonical_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SCCP) unit s f out /\
    canonical_param_prefix f ==>
    canonical_param_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, sccp_prefix_rewrite]
QED

Theorem o2_sccp_no_late_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SCCP) unit s f out /\
    EVERY (\b. no_param_insts b.bb_instructions) (TL f.fn_blocks) ==>
    EVERY (\b. no_param_insts b.bb_instructions) (TL out.fpo_function.fn_blocks)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, sccp_prefix_rewrite]
QED

Triviality affine_inst_prefix_rewrite:
  prefix_rewrite i [af_transform_inst dfg vi i]
Proof
  simp[af_transform_inst_def] >> IF_CASES_TAC >>
  simp[no_param_insts_def] >> IF_CASES_TAC >> simp[no_param_insts_def] >>
  Cases_on `af_rewrite_inst dfg vi i` >> simp[no_param_insts_def] >>
  drule af_rewrite_inst_cases >> strip_tac >>
  gvs[is_pseudo_def, is_param_opcode_iff, no_param_insts_def]
QED

Triviality block_prefix_rewrite_refl:
  !bs. LIST_REL block_prefix_rewrite bs bs
Proof
  Induct >> simp[] >> gen_tac >>
  qexists_tac `MAP (\i. [i]) h.bb_instructions` >>
  qspec_tac (`h.bb_instructions`, `insts`) >>
  Induct >> simp[no_param_insts_def] >> fs[no_param_insts_def] >> rw[]
QED

Triviality block_prefix_rewrite_trans:
  block_prefix_rewrite a b /\ block_prefix_rewrite b c ==>
  block_prefix_rewrite a c
Proof
  `!i xs ys. prefix_rewrite i xs /\ LIST_REL prefix_rewrite xs ys ==>
       prefix_rewrite i (FLAT ys)` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (irule (GEN_ALL prefix_rewrite_pseudos) >> qexists_tac `xs` >> simp[]) >>
     Cases_on `is_param_opcode i.inst_opcode`
     >- (fs[] >> gvs[] >> Cases_on `ys` >> gvs[] >>
         rename1 `j.inst_opcode = i.inst_opcode` >> fs[]) >>
     simp[] >> metis_tac[prefix_rewrite_no_params]) >>
  `!xs chunks. LIST_REL prefix_rewrite xs chunks ==>
     !ys. LIST_REL prefix_rewrite (FLAT chunks) ys ==>
       ?zs. FLAT zs = FLAT ys /\ LIST_REL prefix_rewrite xs zs` by
    (Induct >> simp[] >> qx_gen_tac `i` >> Cases >> simp[] >>
     rpt gen_tac >> strip_tac >> gen_tac >>
     rewrite_tac[LIST_REL_SPLIT1] >> strip_tac >> gvs[] >>
     `prefix_rewrite i (FLAT ys1)` by
       (qpat_x_assum `!i xs ys. _ ==> prefix_rewrite i (FLAT ys)`
          (qspecl_then [`i`, `h`, `ys1`] mp_tac) >> simp[]) >>
     first_x_assum (qspec_then `t` mp_tac) >> simp[] >>
     disch_then (qspec_then `ys2` mp_tac) >> simp[] >>
     disch_then (qx_choose_then `joined` strip_assume_tac) >>
     qexists_tac `FLAT ys1 :: joined` >> simp[FLAT_APPEND]) >>
  strip_tac >> gvs[] >>
  rename1 `LIST_REL _ a.bb_instructions first` >>
  rename1 `LIST_REL _ (FLAT first) second` >>
  first_x_assum (qspecl_then [`a.bb_instructions`, `first`] mp_tac) >> simp[] >>
  disch_then (qspec_then `second` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `joined` strip_assume_tac) >>
  qexists_tac `joined` >> simp[]
QED

Theorem affine_prefix_rewrite:
  LIST_REL block_prefix_rewrite f.fn_blocks (af_transform_function f).fn_blocks
Proof
  match_mp_tac (BETA_RULE (Q.SPECL
    [`\g. LIST_REL block_prefix_rewrite f.fn_blocks g.fn_blocks`, `f`]
    af_transform_function_preserves)) >>
  simp[block_prefix_rewrite_refl] >> rpt strip_tac >>
  `b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions` by
    (qpat_x_assum `MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks = _`
       (mp_tac o Q.AP_TERM `\xs. (LENGTH xs, SND (EL b xs))`) >>
     simp[] >> strip_tac >>
     `b < LENGTH cur.fn_blocks` by metis_tac[] >>
     qpat_x_assum `SND _ = SND _` mp_tac >> simp[EL_MAP]) >>
  qpat_x_assum `EL i (EL b cur.fn_blocks).bb_instructions = _` (SUBST1_TAC o SYM) >>
  irule LIST_REL_trans_same >> conj_tac >- metis_tac[block_prefix_rewrite_trans] >>
  qexists_tac `cur.fn_blocks` >> simp[] >>
  qpat_x_assum `LIST_REL _ _ _` kall_tac >>
  simp[LIST_REL_EL_EQN, EL_LUPDATE] >> rpt strip_tac >>
  Cases_on `n = b` >> simp[]
  >- (qexists_tac `MAP (\j. [j])
          (LUPDATE (af_transform_inst (dfg_build_function cur) (af_compute_fn_var_info f)
            (EL i (EL b cur.fn_blocks).bb_instructions)) i (EL b cur.fn_blocks).bb_instructions)` >>
      simp[doSwapSimTheory.flat_map_singleton, LIST_REL_EL_EQN, EL_MAP, EL_LUPDATE] >>
      rpt strip_tac >>
      rename1 `k < LENGTH (EL b cur.fn_blocks).bb_instructions` >>
      Cases_on `k = i` >> simp[no_param_insts_def] >>
      mp_tac (Q.GENL [`dfg`, `vi`, `i`] affine_inst_prefix_rewrite) >>
      disch_then (qspecl_then [`dfg_build_function cur`, `af_compute_fn_var_info f`,
          `EL i (EL b cur.fn_blocks).bb_instructions`] mp_tac) >>
      simp[no_param_insts_def]) >>
  qexists_tac `MAP (\j. [j]) (EL n cur.fn_blocks).bb_instructions` >>
  simp[doSwapSimTheory.flat_map_singleton, LIST_REL_EL_EQN, EL_MAP, no_param_insts_def]
QED

Theorem o2_affine_folding_pseudos_prefix:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AffineFolding) unit s f out /\
    fn_pseudos_prefix f ==>
    fn_pseudos_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, affine_prefix_rewrite]
QED

Theorem o2_affine_folding_canonical_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AffineFolding) unit s f out /\
    canonical_param_prefix f ==>
    canonical_param_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, affine_prefix_rewrite]
QED

Theorem o2_affine_folding_no_late_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AffineFolding) unit s f out /\
    EVERY (\b. no_param_insts b.bb_instructions) (TL f.fn_blocks) ==>
    EVERY (\b. no_param_insts b.bb_instructions) (TL out.fpo_function.fn_blocks)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, affine_prefix_rewrite]
QED

Triviality remove_unused_inst_prefix_rewrite:
  prefix_rewrite i
    (FILTER (\j. j.inst_opcode <> NOP) [remove_unused_inst live i])
Proof
  Cases_on `is_param_opcode i.inst_opcode`
  >- (`remove_unused_inst live i = i` by
        gs[is_param_opcode_iff, remove_unused_inst_def, is_removable_def,
           is_volatile_def] >>
      gs[is_param_opcode_iff, no_param_insts_def]) >>
  `(remove_unused_inst live i).inst_opcode <> NOP ==>
   remove_unused_inst live i = i` by
    (simp[remove_unused_inst_def] >> rpt IF_CASES_TAC >> simp[mk_nop_inst_def]) >>
  Cases_on `(remove_unused_inst live i).inst_opcode = NOP` >> gs[no_param_insts_def]
QED

Triviality remove_unused_prefix_rewrite:
  LIST_REL block_prefix_rewrite f.fn_blocks (remove_unused_single_pass f).fn_blocks
Proof
  simp[remove_unused_single_pass_def, function_map_transform_def,
       clear_nops_function_def, clear_nops_block_def, remove_unused_block_def,
       MAP_MAP_o, combinTheory.o_DEF, LIST_REL_EL_EQN] >>
  rpt strip_tac >> gvs[EL_MAP] >>
  qabbrev_tac `b = EL n f.fn_blocks` >>
  qabbrev_tac `live = protect_liveness f (remove_unused_phi_vars f) (liveness_analyze f)` >>
  qabbrev_tac `tr = \idx i. remove_unused_inst
    (live_after_at live b.bb_label idx (LENGTH b.bb_instructions)) i` >>
  qexists_tac `MAPi (\idx i. FILTER (\j. j.inst_opcode <> NOP) [tr idx i])
                     b.bb_instructions` >>
  `!xs (tr' : num -> instruction -> instruction).
        FLAT (MAPi (\idx i. [tr' idx i]) xs) = MAPi tr' xs` by
    (Induct >> simp[MAPi_def, combinTheory.o_DEF] >>
     gen_tac >> irule MAPi_CONG >> simp[]) >>
  pop_assum (qspecl_then [`b.bb_instructions`, `tr`]
    (assume_tac o SIMP_RULE (srw_ss()) [FILTER_FLAT, combinTheory.o_DEF] o
     Q.AP_TERM `FILTER (\j. j.inst_opcode <> NOP)`)) >>
  fs[LIST_REL_EL_EQN, EL_MAPi] >> gen_tac >> strip_tac >>
  simp[Abbr `tr`] >> irule (SIMP_RULE (srw_ss()) [] remove_unused_inst_prefix_rewrite)
QED

Triviality remove_unused_prefixes:
  (fn_pseudos_prefix f ==> fn_pseudos_prefix (remove_unused_function f)) /\
  (canonical_param_prefix f ==> canonical_param_prefix (remove_unused_function f))
Proof
  simp[remove_unused_function_def] >>
  Cases_on `remove_unused_iterate f` >> simp[] >>
  qpat_x_assum `remove_unused_iterate f = SOME x` mp_tac >>
  simp[remove_unused_iterate_def] >> qid_spec_tac `x` >>
  ho_match_mp_tac (GEN_ALL OWHILE_INV_IND) >> simp[] >>
  metis_tac[remove_unused_prefix_rewrite, block_prefix_rewrite_rows]
QED

Theorem remove_unused_function_user_count:
  LENGTH (fn_user_param_insts (remove_unused_function f)) =
  LENGTH (fn_user_param_insts f)
Proof
  simp[remove_unused_function_def] >>
  Cases_on `remove_unused_iterate f` >> simp[] >>
  qpat_x_assum `remove_unused_iterate f = SOME x` mp_tac >>
  simp[remove_unused_iterate_def] >> qid_spec_tac `x` >>
  ho_match_mp_tac (GEN_ALL OWHILE_INV_IND) >> simp[] >>
  metis_tac[remove_unused_prefix_rewrite, block_prefix_rewrite_user_count]
QED

Theorem o2_remove_unused_pseudos_prefix:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_RemoveUnusedVariables) unit s f out /\
    fn_pseudos_prefix f ==>
    fn_pseudos_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[remove_unused_prefixes]
QED

Theorem o2_remove_unused_canonical_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_RemoveUnusedVariables) unit s f out /\
    canonical_param_prefix f ==>
    canonical_param_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[remove_unused_prefixes]
QED

Triviality phi_partition_no_params:
  no_param_insts xs ==> no_param_insts (phi_partition_insts xs)
Proof
  simp[phi_partition_insts_def, no_param_insts_def, EVERY_APPEND, EVERY_FILTER,
       EVERY_MEM, MEM_FILTER] >> metis_tac[]
QED

Triviality phi_block_no_params:
  no_param_insts b.bb_instructions ==>
  no_param_insts ((if cfg_reachable_of (cfg_analyze f) b.bb_label
                   then phiTransform$transform_block (dfg_build_function f) b
                   else b with bb_instructions := phi_partition_insts b.bb_instructions).
                  bb_instructions)
Proof
  strip_tac >> IF_CASES_TAC >>
  simp[phiTransformTheory.transform_block_def, phiTransformTheory.transform_insts_def, phi_partition_no_params] >>
  irule phi_partition_no_params >> gvs[no_param_insts_def, EVERY_MAP, EVERY_MEM] >>
  qx_gen_tac `i` >> strip_tac >> Cases_on `phi_single_origin (dfg_build_function f) i` >>
  gvs[phiTransformTheory.transform_inst_def, is_param_opcode_iff] >> res_tac
QED

Triviality phi_transform_no_late_params:
  EVERY (\b. no_param_insts b.bb_instructions) (TL f.fn_blocks) ==>
  EVERY (\b. no_param_insts b.bb_instructions)
    (TL (phiTransform$transform_function f).fn_blocks)
Proof
  Cases_on `f.fn_blocks` >>
  simp[phiTransformTheory.transform_function_def, EVERY_MAP, combinTheory.o_DEF] >>
  simp[EVERY_MEM, phi_block_no_params]
QED

Theorem o2_phi_elimination_no_late_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_PhiElimination) unit s f out /\
    EVERY (\b. no_param_insts b.bb_instructions) (TL f.fn_blocks) ==>
    EVERY (\b. no_param_insts b.bb_instructions) (TL out.fpo_function.fn_blocks)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[phi_transform_no_late_params]
QED

Triviality phi_partition_param_prefix:
  EVERY (\i. is_param_opcode i.inst_opcode) prefix ==>
  phi_partition_insts (prefix ++ rest_insts) = prefix ++ phi_partition_insts rest_insts
Proof
  strip_tac >>
  `EVERY (\i. is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) prefix` by
    (gvs[EVERY_MEM, is_param_opcode_iff] >>
     rpt strip_tac >> res_tac >> gvs[is_pseudo_def, is_terminator_def]) >>
  `FILTER (\i. is_pseudo i.inst_opcode) prefix = prefix /\
   FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) prefix = [] /\
   FILTER (\i. is_terminator i.inst_opcode) prefix = []` by
    (simp[FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM] >> fs[EVERY_MEM]) >>
  simp[phi_partition_insts_def, FILTER_APPEND]
QED

Theorem o2_phi_elimination_canonical_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_PhiElimination) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ canonical_param_prefix f ==>
    canonical_param_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       o1_fn_shape_at_def] >>
  rpt strip_tac >> gvs[] >>
  qpat_x_assum `canonical_param_prefix f` (mp_tac o REWRITE_RULE [canonical_param_prefix_iff]) >>
  disch_then (qx_choosel_then [`entry`, `rest`, `users`, `fmp`, `retpc`, `rest_insts`]
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  `!xs k. param_insts_from k xs ==> EVERY (\i. is_param_opcode i.inst_opcode) xs` by
    (Induct >> simp[param_insts_from_def, param_inst_at_def] >> metis_tac[]) >>
  `EVERY (\i. is_param_opcode i.inst_opcode) (users ++ fmp ++ retpc)` by
    metis_tac[] >>
  `MAP (phiTransform$transform_inst (dfg_build_function f)) entry.bb_instructions =
   entry.bb_instructions` by
    (`MAP (phiTransform$transform_inst (dfg_build_function f)) entry.bb_instructions =
      MAP I entry.bb_instructions` suffices_by simp[] >>
     irule MAP_CONG >> simp[] >>
     gvs[first_block_no_phi_def, EVERY_MEM] >>
     metis_tac[transform_inst_non_phi, is_phi_inst_def]) >>
  mp_tac phi_transform_no_late_params >>
  simp[phiTransformTheory.transform_function_def] >> strip_tac >>
  simp[canonical_param_prefix_iff, phiTransformTheory.transform_function_def] >>
  qexistsl_tac [`users`, `fmp`, `retpc`, `phi_partition_insts rest_insts`] >>
  Cases_on `cfg_reachable_of (cfg_analyze f) entry.bb_label` >>
  simp[phiTransformTheory.transform_block_def, phiTransformTheory.transform_insts_def, phi_partition_no_params] >>
  fs[APPEND_ASSOC, phi_partition_param_prefix]
QED

Triviality prefix_identity_chunks:
  !xs. FLAT (MAP (\i. [i]) xs) = xs /\ LIST_REL prefix_rewrite xs (MAP (\i. [i]) xs)
Proof
  Induct >> fs[no_param_insts_def]
QED

Triviality branch_block_prefix_rewrite:
  branch_opt_block_supply dfg live s b = (b',t) ==> block_prefix_rewrite b b'
Proof
  strip_tac >>
  `b' = b \/ ?last_inst xs suffix.
    b.bb_instructions = xs ++ [last_inst] /\ b'.bb_instructions = xs ++ suffix /\
    last_inst.inst_opcode = JNZ /\
    EVERY (\i. ~is_pseudo i.inst_opcode) suffix /\ no_param_insts suffix` by
    (qspec_then `b.bb_instructions` strip_assume_tac SNOC_CASES >>
     fs[branch_opt_block_supply_def, AllCaseEqs(), SNOC_APPEND] >>
     gvs[] >>
     simp[GSYM SNOC_APPEND, mk_inst_def, is_pseudo_def, is_param_opcode_iff, no_param_insts_def] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >> gvs[]
  >- (qexists_tac `MAP (\i. [i]) b.bb_instructions` >> simp[prefix_identity_chunks]) >>
  qexists_tac `MAP (\i. [i]) xs ++ [suffix]` >>
  simp[FLAT_APPEND, prefix_identity_chunks, LIST_REL_APPEND_EQ, is_pseudo_def,
       is_param_opcode_iff]
QED

Triviality branch_blocks_prefix_rewrite:
  !bbs s bbs' t. branch_opt_blocks_supply dfg live s bbs = (bbs',t) ==>
  LIST_REL block_prefix_rewrite bbs bbs'
Proof
  Induct >> simp[branch_opt_blocks_supply_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[branch_block_prefix_rewrite]
QED

Theorem branch_prefix_rewrite:
  branch_opt_function_supply live s f = (g,t) ==>
  LIST_REL block_prefix_rewrite f.fn_blocks g.fn_blocks
Proof
  simp[branch_opt_function_supply_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> metis_tac[branch_blocks_prefix_rewrite]
QED

Theorem o2_branch_opt_pseudos_prefix:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_BranchOptimization) unit s f out /\
    fn_pseudos_prefix f ==>
    fn_pseudos_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, branch_prefix_rewrite]
QED

Theorem o2_branch_opt_canonical_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_BranchOptimization) unit s f out /\
    canonical_param_prefix f ==>
    canonical_param_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, branch_prefix_rewrite]
QED

Triviality assert_merge_chunks:
  !xs mp s ys t.
    ac_merge_insts cands mp s xs = (ys,t) /\
    (!i mc. MEM i xs /\ MEM mc cands /\
       (mc.mc_first_id = i.inst_id \/ mc.mc_second_id = i.inst_id) ==>
       i.inst_opcode = ASSERT) ==>
    ?groups. ys = FLAT groups /\ LIST_REL prefix_rewrite xs groups
Proof
  Induct >> simp[ac_merge_insts_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  first_x_assum drule >> impl_tac >- metis_tac[] >>
  strip_tac >>
  rename1 `ac_merge_inst cands mp s h = (mp1, segment, s1)` >>
  qexistsl_tac [`segment`, `groups`] >> simp[] >>
  drule ac_merge_inst_cases >> strip_tac >> gvs[] >>
  Cases_on `EXISTS (\mc. mc.mc_first_id = h.inst_id) cands` >>
  simp[no_param_insts_def] >> fs[EXISTS_MEM] >>
  `h.inst_opcode = ASSERT` by metis_tac[] >>
  simp[is_pseudo_def, is_param_opcode_iff, no_param_insts_def]
QED

Triviality assert_block_prefix_rewrite:
  ac_transform_block dfg s b = (b',t) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) b.bb_instructions) ==>
  block_prefix_rewrite b b'
Proof
  simp[ac_transform_block_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> drule assert_merge_chunks >>
  disch_then irule >>
  metis_tac[ac_scan_names_asserts]
QED

Triviality assert_blocks_prefix_rewrite:
  !bbs s bbs' t. ac_transform_blocks dfg s bbs = (bbs',t) /\
  EVERY (\b. ALL_DISTINCT (MAP (\i. i.inst_id) b.bb_instructions)) bbs ==>
  LIST_REL block_prefix_rewrite bbs bbs'
Proof
  Induct >> simp[ac_transform_blocks_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[assert_block_prefix_rewrite]
QED

Theorem assert_prefix_rewrite:
  ac_transform_function s f = (g,t) /\ fn_inst_ids_distinct f ==>
  LIST_REL block_prefix_rewrite f.fn_blocks g.fn_blocks
Proof
  simp[ac_transform_function_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  irule assert_blocks_prefix_rewrite >> conj_tac
  >- (qexistsl_tac [`dfg_build_function f`, `s`, `t`] >> simp[]) >>
  simp[EVERY_MEM] >> metis_tac[fn_inst_ids_distinct_block]
QED

Theorem o2_assert_combiner_pseudos_prefix:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AssertCombiner) unit s f out /\
    fn_inst_ids_distinct f /\ fn_pseudos_prefix f ==>
    fn_pseudos_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, assert_prefix_rewrite]
QED

Theorem o2_assert_combiner_canonical_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AssertCombiner) unit s f out /\
    fn_inst_ids_distinct f /\ canonical_param_prefix f ==>
    canonical_param_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[block_prefix_rewrite_rows, assert_prefix_rewrite]
QED

Triviality cse_from_snapshot_pseudo_identity:
  wf_function f /\ avail_analyze f = SOME result /\
  MEM i (fn_insts f) /\ is_pseudo i.inst_opcode ==>
  cse_inst n ids (dfg_build_function f)
    (OPTION_BIND (avail_result_key result i) (\key.
       OPTION_MAP ($, key) (FLOOKUP result.aw_snapshots i.inst_id))) i = i
Proof
  strip_tac >>
  qabbrev_tac `snapshot = OPTION_BIND (avail_result_key result i) (\key.
       OPTION_MAP ($, key) (FLOOKUP result.aw_snapshots i.inst_id))` >>
  mp_tac (Q.INST [`cutoff` |-> `n`, `dfg` |-> `dfg_build_function f`,
                  `inst` |-> `i`] cse_inst_replay_cases) >>
  disch_then (DISJ_CASES_THEN2 ACCEPT_TAC strip_assume_tac) >>
  qpat_x_assum `snapshot = SOME _` mp_tac >>
  Cases_on `avail_result_key result i` >> simp[Abbr `snapshot`, OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> gvs[] >>
  drule_all cse_avail_result_key_opcode >> strip_tac >>
  drule_all cse_avail_source_provenance >> strip_tac >> gvs[]
QED

Triviality cse_single_pass_prefix_rewrite:
  wf_function f ==>
  LIST_REL block_prefix_rewrite f.fn_blocks (cse_single_pass n f).fn_blocks
Proof
  strip_tac >>
  Cases_on `avail_analyze f` >> simp[cse_single_pass_def, block_prefix_rewrite_refl] >>
  simp[function_map_transform_def, LIST_REL_EL_EQN, EL_MAP] >>
  qx_gen_tac `bi` >> strip_tac >> qabbrev_tac `b = EL bi f.fn_blocks` >>
  simp[cse_block_transform_def] >>
  qabbrev_tac `rewrite = \i. cse_inst n (set (MAP (\j. j.inst_id) b.bb_instructions))
      (dfg_build_function f) (OPTION_BIND (avail_result_key x i) (\key.
        OPTION_MAP ($, key) (FLOOKUP x.aw_snapshots i.inst_id))) i` >>
  qexists_tac `MAP (\i. [rewrite i]) b.bb_instructions` >>
  `!xs. FLAT (MAP (\i. [rewrite i]) xs) = MAP rewrite xs` by (Induct >> simp[]) >>
  simp[LIST_REL_EL_EQN, EL_MAP] >>
  qx_gen_tac `idx` >> strip_tac >>
  qabbrev_tac `i = EL idx b.bb_instructions` >>
  `MEM i (fn_insts f)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists_tac `b` >> simp[Abbr `b`, Abbr `i`, EL_MEM]) >>
  Cases_on `is_pseudo i.inst_opcode`
  >- (`rewrite i = i` by (simp[Abbr `rewrite`] >> irule cse_from_snapshot_pseudo_identity >> simp[]) >>
      simp[no_param_insts_def]) >>
  `~is_param_opcode i.inst_opcode` by
    (strip_tac >> gvs[is_param_opcode_iff, is_pseudo_def]) >>
  simp[Abbr `rewrite`] >>
  mp_tac (Q.INST [`cutoff` |-> `n`, `inst` |-> `i`,
    `ids` |-> `set (MAP (\j. j.inst_id) b.bb_instructions)`,
    `dfg` |-> `dfg_build_function f`,
    `snapshot` |-> `OPTION_BIND (avail_result_key x i) (\key.
        OPTION_MAP ($, key) (FLOOKUP x.aw_snapshots i.inst_id))`] cse_inst_replay_cases) >>
  strip_tac >> gvs[mk_assign_inst_def, mk_nop_inst_def, no_param_insts_def,
                    is_pseudo_def, is_param_opcode_iff]
QED

Triviality cse_prefixes:
  wf_function f ==>
  (fn_pseudos_prefix f ==> fn_pseudos_prefix (cse_function n f)) /\
  (canonical_param_prefix f ==> canonical_param_prefix (cse_function n f))
Proof
  strip_tac >> simp[cse_function_def] >>
  Cases_on `cse_iterate n f` >> simp[] >>
  `wf_function x /\
   (fn_pseudos_prefix f ==> fn_pseudos_prefix x) /\
   (canonical_param_prefix f ==> canonical_param_prefix x)` suffices_by simp[] >>
  qpat_x_assum `cse_iterate n f = SOME x` mp_tac >>
  simp[cse_iterate_def] >> qid_spec_tac `x` >>
  ho_match_mp_tac (GEN_ALL OWHILE_INV_IND) >> simp[] >>
  rpt strip_tac >>
  metis_tac[cse_single_pass_prefix_rewrite, block_prefix_rewrite_rows,
            cse_single_pass_preserves_wf_function]
QED

Theorem cse_function_user_count:
  wf_function f ==>
  LENGTH (fn_user_param_insts (cse_function n f)) =
  LENGTH (fn_user_param_insts f)
Proof
  strip_tac >> simp[cse_function_def] >>
  Cases_on `cse_iterate n f` >> simp[] >>
  `wf_function x /\ LENGTH (fn_user_param_insts x) = LENGTH (fn_user_param_insts f)` suffices_by simp[] >>
  qpat_x_assum `cse_iterate n f = SOME x` mp_tac >>
  simp[cse_iterate_def] >> qid_spec_tac `x` >>
  ho_match_mp_tac (GEN_ALL OWHILE_INV_IND) >> simp[] >>
  rpt strip_tac >> metis_tac[cse_single_pass_prefix_rewrite,
    block_prefix_rewrite_user_count, cse_single_pass_preserves_wf_function]
QED

Theorem o2_cse_pseudos_prefix:
  !n rp unit s f out.
    fn_pass_step rp (CFP_CSE n) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ fn_pseudos_prefix f ==>
    fn_pseudos_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       o1_fn_shape_at_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[cse_prefixes]
QED

Theorem o2_cse_canonical_params:
  !n rp unit s f out.
    fn_pass_step rp (CFP_CSE n) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ canonical_param_prefix f ==>
    canonical_param_prefix out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       o1_fn_shape_at_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[cse_prefixes]
QED

Theorem o2_make_ssa_no_late_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_MakeSSA) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    EVERY (\b. no_param_insts b.bb_instructions) (TL f.fn_blocks) ==>
    EVERY (\b. no_param_insts b.bb_instructions) (TL out.fpo_function.fn_blocks)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, o1_fn_shape_at_def] >>
  rpt gen_tac >> Cases_on `make_ssa_current_fn s f` >> simp[] >> strip_tac >> gvs[] >>
  Cases_on `f.fn_blocks` >> gvs[wf_function_def, fn_has_entry_def] >>
  rename1 `f.fn_blocks = entry::rest` >>
  drule make_ssa_current_fn_labels >> gvs[fn_labels_def] >>
  rename1 `make_ssa_current_fn s f = (g,t)` >>
  Cases_on `g.fn_blocks` >> gvs[] >>
  rename1 `g.fn_blocks = entry'::rest'` >>
  `EVERY (\b. EVERY (\i. b.bb_label <> entry.bb_label ==>
       ~is_param_opcode i.inst_opcode) b.bb_instructions) g.fn_blocks` by
    (drule make_ssa_current_fn_opcodes >>
     disch_then (qspec_then `\lbl op. lbl <> entry.bb_label ==> ~is_param_opcode op` mp_tac) >>
     simp[is_param_opcode_def] >> disch_then irule >>
     gvs[no_param_insts_def, EVERY_MEM] >> metis_tac[]) >>
  strip_tac >>
  `~MEM entry.bb_label (MAP (\b. b.bb_label) rest')` by fs[] >>
  gvs[no_param_insts_def, EVERY_MEM, MEM_MAP] >> metis_tac[]
QED

Triviality ao_resolve_prefix_rewrite:
  prefix_rewrite i [ao_resolve_iszero_inst targets i]
Proof
  simp[ao_resolve_iszero_inst_def, param_inst_at_def, no_param_insts_def] >>
  rw[] >> simp[ao_resolve_iszero_op_def]
QED

Triviality ao_pre_flip_pseudos:
  is_pseudo (ao_pre_flip_inst i).inst_opcode = is_pseudo i.inst_opcode
Proof
  simp[ao_pre_flip_inst_def] >> rpt CASE_TAC >> gvs[] >>
  Cases_on `i.inst_opcode` >> gs[is_comparator_def, flip_comparison_opcode_def, is_pseudo_def]
QED

Triviality ao_post_flip_fields:
  (ao_post_flip_inst i).inst_opcode = i.inst_opcode
Proof
  simp[ao_post_flip_inst_def] >> rpt CASE_TAC >> gvs[]
QED

Triviality ao_post_flip_nonpseudos:
  !xs. EVERY (\i. ~is_pseudo i.inst_opcode) xs ==>
  EVERY (\i. ~is_pseudo i.inst_opcode) (ao_post_flip_result xs)
Proof
  recInduct ao_post_flip_result_ind >>
  simp[ao_post_flip_result_def, ao_post_flip_fields, SF CONJ_ss]
QED

Triviality ao_producer_nonpseudos:
  ~is_pseudo i.inst_opcode /\ ao_opt_producer dfg i = SOME xs ==>
  EVERY (\j. ~is_pseudo j.inst_opcode) xs
Proof
  simp[ao_opt_producer_def] >> rpt CASE_TAC >> rw[] >> simp[is_pseudo_def]
QED

Triviality ao_scalar_nonpseudos:
  ~is_pseudo i.inst_opcode ==>
  EVERY (\j. ~is_pseudo j.inst_opcode) (ao_opt_shift i) /\
  EVERY (\j. ~is_pseudo j.inst_opcode) (ao_opt_signextend ra lbl idx i) /\
  EVERY (\j. ~is_pseudo j.inst_opcode) (ao_opt_exp i) /\
  EVERY (\j. ~is_pseudo j.inst_opcode) (ao_opt_addsub i) /\
  EVERY (\j. ~is_pseudo j.inst_opcode) (ao_opt_and i) /\
  EVERY (\j. ~is_pseudo j.inst_opcode) (ao_opt_muldiv i) /\
  EVERY (\j. ~is_pseudo j.inst_opcode) (ao_opt_or dfg i) /\
  EVERY (\j. ~is_pseudo j.inst_opcode) (ao_opt_eq dfg fr i)
Proof
  rw[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def, ao_opt_addsub_def,
     ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def] >>
  rpt CASE_TAC >> gvs[is_pseudo_def] >> rpt (pairarg_tac >> gvs[is_pseudo_def])
QED

Triviality ao_comparator_nonpseudos:
  ~is_pseudo i.inst_opcode ==>
  EVERY (\j. ~is_pseudo j.inst_opcode) (ao_opt_comparator dfg ra lbl idx fr i)
Proof
  strip_tac >> simp[ao_opt_comparator_def] >>
  Cases_on `i.inst_operands` >> simp[] >>
  Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx i (i.inst_opcode = GT \/ i.inst_opcode = SGT)
      (i.inst_opcode = SGT \/ i.inst_opcode = SLT)` >> fs[is_pseudo_def] >>
  pairarg_tac >> simp[] >>
  Cases_on `fr "iz"` >> Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def] >>
  rpt (IF_CASES_TAC >> gvs[is_pseudo_def]) >> gvs[is_pseudo_def]
QED

Triviality ao_peephole_nonpseudos:
  ~is_pseudo i.inst_opcode ==>
  EVERY (\j. ~is_pseudo j.inst_opcode) (ao_peephole_inst dfg ra lbl idx fr i)
Proof
  strip_tac >> simp[ao_peephole_inst_def] >>
  rpt IF_CASES_TAC >> gvs[ao_scalar_nonpseudos, ao_comparator_nonpseudos]
QED

Triviality ao_transform_pseudo:
  is_pseudo i.inst_opcode ==>
  ao_transform_inst dfg ra lbl idx targets fr i = [ao_resolve_iszero_inst targets i]
Proof
  strip_tac >> simp[ao_transform_inst_def] >>
  qabbrev_tac `i0 = ao_resolve_iszero_inst targets i` >>
  `i0.inst_opcode = i.inst_opcode` by simp[Abbr `i0`, ao_resolve_iszero_inst_fields] >>
  `is_pseudo i0.inst_opcode` by simp[] >>
  `ao_pre_flip_inst i0 = i0 /\ ao_post_flip_inst i0 = i0` by
    (simp[ao_pre_flip_inst_def, ao_post_flip_inst_def] >>
     rpt CASE_TAC >> gvs[fmpStepContractTheory.is_pseudo_param_or_phi, is_param_opcode_iff, is_comparator_def]) >>
  `ao_opt_producer dfg i0 = NONE /\ ao_peephole_inst dfg ra lbl idx fr i0 = [i0]` by
    (fs[fmpStepContractTheory.is_pseudo_param_or_phi, is_param_opcode_iff] >>
     gvs[ao_opt_producer_def, ao_peephole_inst_def]) >>
  simp[ao_post_flip_result_def]
QED

Triviality ao_transform_prefix_rewrite:
  prefix_rewrite i (ao_transform_inst dfg ra lbl idx targets fr i)
Proof
  Cases_on `is_pseudo i.inst_opcode`
  >- (SUBST1_TAC (MATCH_MP ao_transform_pseudo (ASSUME ``is_pseudo i.inst_opcode``)) >>
      ACCEPT_TAC ao_resolve_prefix_rewrite) >>
  `~is_param_opcode i.inst_opcode` by fs[fmpStepContractTheory.is_pseudo_param_or_phi] >>
  simp[] >>
  `EVERY (\j. ~is_pseudo j.inst_opcode) (ao_transform_inst dfg ra lbl idx targets fr i)`
    suffices_by (simp[EVERY_MEM, no_param_insts_def, fmpStepContractTheory.is_pseudo_param_or_phi] >> metis_tac[]) >>
  simp[ao_transform_inst_def] >>
  qabbrev_tac `i0 = ao_resolve_iszero_inst targets i` >>
  `~is_pseudo i0.inst_opcode` by simp[Abbr `i0`, ao_resolve_iszero_inst_def] >>
  rpt IF_CASES_TAC >> simp[] >> CASE_TAC >> simp[] >>
  irule ao_post_flip_nonpseudos >>
  metis_tac[ao_peephole_nonpseudos, ao_producer_nonpseudos, ao_pre_flip_pseudos]
QED

Triviality mapped_chunks_preserve_prefix:
  (!i. MEM i (fn_insts f) ==> prefix_rewrite i (edit i)) ==>
  LIST_REL block_prefix_rewrite f.fn_blocks
    (MAP (\b. b with bb_instructions := FLAT (MAP edit b.bb_instructions)) f.fn_blocks)
Proof
  simp[LIST_REL_EL_EQN, EL_MAP] >> rpt strip_tac >>
  qexists_tac `MAP edit (EL n f.fn_blocks).bb_instructions` >>
  simp[EL_MAP] >> qx_gen_tac `idx` >> strip_tac >>
  first_x_assum irule >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  qexists_tac `EL n f.fn_blocks` >> simp[EL_MEM]
QED

Triviality ao_offset_prefix_rewrite:
  prefix_rewrite i [ao_handle_offset_inst i]
Proof
  simp[ao_handle_offset_inst_def] >> rpt CASE_TAC >>
  gvs[no_param_insts_def, is_pseudo_def, is_param_opcode_iff] >> metis_tac[]
QED

Triviality ao_post_cmp_prefix_rewrite:
  prefix_rewrite i [ao_post_flip_cmp_inst i]
Proof
  simp[ao_post_flip_cmp_inst_def, is_comparator_def, is_pseudo_def] >>
  rpt CASE_TAC >>
  gvs[no_param_insts_def, is_pseudo_def, is_param_opcode_iff, flip_comparison_opcode_def] >> metis_tac[]
QED

Triviality ao_cmp_pseudo_prefix_rewrite:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts f)) /\ MEM i (fn_insts f) /\
  set insts SUBSET set (fn_insts f) /\
  ao_cmp_flip_scan (dfg_build_function f) insts = (flips,removes,inserts) /\
  ao_name_inserts_supply s inserts = (named,t) ==>
  prefix_rewrite i (ao_cmp_flip_apply_inst flips removes named i)
Proof
  strip_tac >>
  `fn_inst_ids_distinct f` by fs[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] >>
  drule_all algebraicOptWfProofsTheory.ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  Cases_on `is_pseudo i.inst_opcode`
  >- (`ALOOKUP flips i.inst_id = NONE` by
        (Cases_on `ALOOKUP flips i.inst_id` >> simp[] >>
         PairCases_on `x` >> qpat_x_assum `!i opc w op. _` drule_all >>
         strip_tac >> gvs[is_comparator_def, is_pseudo_def]) >>
      `~MEM i.inst_id removes` by
        (strip_tac >> drule_all ao_cmp_remove_lookup_cert >> strip_tac >> gvs[is_pseudo_def]) >>
      `ALOOKUP named i.inst_id = NONE` by
        (Cases_on `ALOOKUP named i.inst_id` >> simp[] >>
         drule ALOOKUP_MEM >> PairCases_on `x` >> strip_tac >>
         drule_all ao_cmp_named_origin >> strip_tac >>
         drule_all ao_cmp_insert_lookup_cert >> strip_tac >> gvs[is_pseudo_def]) >>
      simp[ao_cmp_flip_apply_inst_def, no_param_insts_def]) >>
  `~is_param_opcode i.inst_opcode` by fs[fmpStepContractTheory.is_pseudo_param_or_phi] >>
  Cases_on `ALOOKUP flips i.inst_id`
  >- (simp[ao_cmp_flip_apply_inst_def] >>
      Cases_on `MEM i.inst_id removes` >> simp[no_param_insts_def, is_pseudo_def, is_param_opcode_def] >>
      Cases_on `ALOOKUP named i.inst_id` >> simp[no_param_insts_def] >>
      PairCases_on `x` >> simp[no_param_insts_def, is_pseudo_def, is_param_opcode_def]) >>
  PairCases_on `x` >> qpat_x_assum `!i opc w op. _` drule_all >> strip_tac >>
  gvs[ao_cmp_flip_apply_inst_def, is_comparator_def,
      no_param_insts_def, is_pseudo_def, is_param_opcode_def]
QED

Triviality ao_supply_insts_prefix_rewrite:
  fn_inst_ids_distinct fn ==>
  LIST_REL block_prefix_rewrite fn.fn_blocks
    (FST (ao_visit ra targets (fn,s) p)).fn_blocks
Proof
  strip_tac >> PairCases_on `p` >> Cases_on `FIND (\i. i.inst_id = p2) (fn_insts fn)`
  >- simp[ao_visit_def, block_prefix_rewrite_refl] >>
  rename1 `FIND _ _ = SOME i` >> Cases_on `ao_alloc_fresh s` >>
  rename1 `ao_alloc_fresh s = (fr,t)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function fn) targets` >>
  qabbrev_tac `d = dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] fn)` >>
  qabbrev_tac `out = ao_transform_inst d ra p0 p1 live fr i` >>
  qabbrev_tac `mid = ao_put p2 out fn` >>
  `LIST_REL block_prefix_rewrite fn.fn_blocks mid.fn_blocks` by
    (simp[Abbr `mid`, ao_put_def] >> irule mapped_chunks_preserve_prefix >>
     gen_tac >> strip_tac >> BETA_TAC >> IF_CASES_TAC >-
       (`i' = i` by (drule FIND_P >> simp[] >> metis_tac[FIND_MEM,
                            algebraicOptSupplyProofsTheory.ao_fn_inst_id_injective]) >>
        simp[Abbr `out`, ao_transform_prefix_rewrite]) >> simp[no_param_insts_def]) >>
  Cases_on `~is_comparator i.inst_opcode` >-
    (`ao_visit ra targets (fn,s) (p0,p1,p2) = (mid,t)` by
       (simp[Abbr `mid`, Abbr `out`, Abbr `d`] >> irule ao_visit_one_put >> fs[Abbr `live`]) >> simp[]) >>
  `ao_visit ra targets (fn,s) (p0,p1,p2) = ao_cmp_flip_function_supply d t out mid` by
    simp[ao_visit_def, Abbr `mid`, Abbr `out`, Abbr `d`, Abbr `live`] >>
  `ao_cmp_flip_function_supply d t out mid = ao_cmp_flip_function_supply (dfg_build_function mid) t out mid` by
    (simp[Abbr `mid`] >> irule (GEN_ALL ao_visit_flip_dfg) >> metis_tac[markerTheory.Abbrev_def]) >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) out` >> PairCases_on `r` >>
  Cases_on `NULL q` >- gvs[ao_cmp_flip_function_supply_def] >>
  `?u. out = [u] /\ u.inst_id = p2` by
    (Cases_on `q` >> fs[] >> PairCases_on `h` >>
     `MEM (h0,h1,h2,h3) ((h0,h1,h2,h3)::t')` by simp[] >>
     drule_all ao_cmp_flip_scan_flip_origin >> strip_tac >>
     `out = [inst]` by fs[Abbr `out`, ao_transform_inst_comparator_singleton] >>
     `ao_rewrite_layout i fr out` by
       (drule algebraicOptSupplyProofsTheory.ao_alloc_fresh_props >> simp[Abbr `out`, ao_transform_inst_layout]) >>
     drule FIND_P >> strip_tac >> gvs[ao_rewrite_layout_def]) >>
  `fn_insts mid = MAP (\j. if j.inst_id = p2 then u else j) (fn_insts fn)` by
    (`!j. (if j.inst_id = p2 then out else [j]) = [if j.inst_id = p2 then u else j]` by rw[] >>
     simp[Abbr `mid`, ao_put_def, fn_insts_def, fn_insts_blocks_flat, MAP_MAP_o,
          combinTheory.o_DEF, MAP_FLAT, doSwapSimTheory.flat_map_singleton]) >>
  `MAP (\i. i.inst_id) (fn_insts mid) = MAP (\i. i.inst_id) (fn_insts fn)` by
    (simp[MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f] >> rw[]) >>
  `MEM u (fn_insts mid)` by (drule FIND_P >> drule FIND_MEM >> simp[MEM_MAP] >> metis_tac[]) >>
  namedCases_on `ao_name_inserts_supply t r1` ["named next"] >> gvs[ao_cmp_flip_function_supply_def] >>
  irule LIST_REL_trans_same >> conj_tac >- metis_tac[block_prefix_rewrite_trans] >>
  qexists_tac `mid.fn_blocks` >> simp[ao_cmp_flip_apply_fn_def] >>
  irule mapped_chunks_preserve_prefix >> gen_tac >> strip_tac >> BETA_TAC >>
  irule (Q.INST [`f` |-> `mid`, `insts` |-> `[u]`, `s` |-> `t`, `t` |-> `next`, `inserts` |-> `r1`]
    ao_cmp_pseudo_prefix_rewrite) >> qexistsl_tac [`mid`, `next`, `r1`, `t`, `u`] >>
  fs[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt]
QED

Triviality ao_supply_blocks_prefix_rewrite:
  !ps fn s.
    fn_inst_ids_distinct fn /\
    EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) ==>
    LIST_REL block_prefix_rewrite fn.fn_blocks
      (FST (FOLDL (ao_visit ra targets) (fn,s) ps)).fn_blocks
Proof
  rpt strip_tac >> Cases_on `FOLDL (ao_visit ra targets) (fn,s) ps` >>
  rename1 `FOLDL _ _ _ = (out,t)` >>
  mp_tac (Q.INST [`Q` |-> `\ps g u. LIST_REL block_prefix_rewrite fn.fn_blocks g.fn_blocks`]
    (Q.SPECL [`ps`, `fn`, `s`, `out`, `t`] ao_fold_ids)) >>
  impl_tac >- (simp[block_prefix_rewrite_refl] >> rpt gen_tac >> strip_tac >>
    `LIST_REL block_prefix_rewrite g.fn_blocks g'.fn_blocks` by
      (mp_tac (Q.INST [`fn` |-> `g`, `s` |-> `t'`, `p` |-> `p`] ao_supply_insts_prefix_rewrite) >>
       simp[]) >>
    irule LIST_REL_trans_same >> metis_tac[block_prefix_rewrite_trans]) >> simp[]
QED

Triviality ao_supply_prefixes:
  wf_function f /\ wf_ssa f /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  ao_transform_function_supply s f = (g,t) ==>
  (fn_pseudos_prefix f ==> fn_pseudos_prefix g) /\
  (canonical_param_prefix f ==> canonical_param_prefix g) /\
  (EVERY (\b. no_param_insts b.bb_instructions) (TL f.fn_blocks) ==>
   EVERY (\b. no_param_insts b.bb_instructions) (TL g.fn_blocks))
Proof
  strip_tac >>
  qabbrev_tac `f0 = f with fn_blocks :=
    MAP (\b. b with bb_instructions := MAP ao_handle_offset_inst b.bb_instructions) f.fn_blocks` >>
  `LIST_REL block_prefix_rewrite f.fn_blocks f0.fn_blocks` by
    (mp_tac (Q.INST [`edit` |-> `\i. [ao_handle_offset_inst i]`] mapped_chunks_preserve_prefix) >>
     impl_tac >- (gen_tac >> strip_tac >> BETA_TAC >> irule (GEN_ALL ao_offset_prefix_rewrite)) >>
     simp[Abbr `f0`, doSwapSimTheory.flat_map_singleton]) >>
  `MAP (\i. i.inst_id) (fn_insts f0) = MAP (\i. i.inst_id) (fn_insts f)` by
    simp[Abbr `f0`, ao_offset_function_ids_outputs] >>
  `fn_inst_ids_distinct f0 /\ EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts f0)` by
    (imp_res_tac algebraicOptSupplyProofsTheory.ao_initial_inst_id_bound >>
     fs[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt, wf_function_def] >>
     qpat_assum `MAP _ (fn_insts f0) = _` (mp_tac o AP_TERM ``EVERY (\n. n < s.irs_next_inst)``) >>
     simp[EVERY_MAP, combinTheory.o_DEF]) >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  simp[ao_transform_function_supply_def] >>
  qpat_assum `Abbrev (f0 = _)`
    (fn th => REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  Cases_on `FOLDL (ao_visit (range_analyze f) (ao_compute_fn_iszero_targets f0)) (f0,s) (ao_places f0)` >>
  rename1 `FOLDL _ _ _ = (mid,u)` >> simp[] >> strip_tac >> gvs[] >>
  `LIST_REL block_prefix_rewrite f0.fn_blocks mid.fn_blocks` by
    (qspecl_then [`ao_places f0`, `f0`, `s`] mp_tac
       (Q.INST [`ra` |-> `range_analyze f`, `targets` |-> `ao_compute_fn_iszero_targets f0`]
         ao_supply_blocks_prefix_rewrite) >> simp[]) >>
  `LIST_REL block_prefix_rewrite mid.fn_blocks (ao_post_flip_cmp_function mid).fn_blocks` by
    (mp_tac (Q.INST [`f` |-> `mid`, `edit` |-> `\i. [ao_post_flip_cmp_inst i]`]
       mapped_chunks_preserve_prefix) >>
     impl_tac >- (gen_tac >> strip_tac >> BETA_TAC >> irule (GEN_ALL ao_post_cmp_prefix_rewrite)) >>
     simp[ao_post_flip_cmp_function_def, doSwapSimTheory.flat_map_singleton]) >>
  irule block_prefix_rewrite_rows >>
  irule LIST_REL_trans_same >> conj_tac >- metis_tac[block_prefix_rewrite_trans] >>
  qexists_tac `mid.fn_blocks` >> simp[] >>
  irule LIST_REL_trans_same >> metis_tac[block_prefix_rewrite_trans]
QED

Triviality ao_step_prefixes:
  fn_pass_step rp (CFP_Simple VP_AlgebraicOptimization) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ ir_supply_inst_ok s ==>
  (fn_pseudos_prefix f ==> fn_pseudos_prefix out.fpo_function) /\
  (canonical_param_prefix f ==> canonical_param_prefix out.fpo_function) /\
  (EVERY (\b. no_param_insts b.bb_instructions) (TL f.fn_blocks) ==>
   EVERY (\b. no_param_insts b.bb_instructions) (TL out.fpo_function.fn_blocks))
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       o1_fn_shape_at_def] >>
  Cases_on `ao_transform_function_supply s f` >> simp[] >>
  strip_tac >> gvs[] >>
  `ir_supply_covers_fn s f` by
    metis_tac[lookup_unique_function_member, ir_supply_covers_unit_member] >>
  drule_all_then ACCEPT_TAC ao_supply_prefixes
QED

Theorem o2_algebraic_opt_pseudos_prefix:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AlgebraicOptimization) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ ir_supply_inst_ok s /\
    fn_pseudos_prefix f ==> fn_pseudos_prefix out.fpo_function
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ao_step_prefixes >> simp[]
QED

Theorem o2_algebraic_opt_canonical_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AlgebraicOptimization) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ ir_supply_inst_ok s /\
    canonical_param_prefix f ==> canonical_param_prefix out.fpo_function
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ao_step_prefixes >> simp[]
QED

Theorem o2_algebraic_opt_no_late_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AlgebraicOptimization) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ ir_supply_inst_ok s /\
    EVERY (\b. no_param_insts b.bb_instructions) (TL f.fn_blocks) ==>
    EVERY (\b. no_param_insts b.bb_instructions) (TL out.fpo_function.fn_blocks)
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ao_step_prefixes >> simp[]
QED

Triviality rename_current_param_at:
  rename_current_inst s rs i = (rs',s',j) /\ param_inst_at k i ==>
  param_inst_at k j
Proof
  strip_tac >> fs[param_inst_at_def, is_param_opcode_iff, rename_current_inst_def] >>
  pairarg_tac >> gvs[rename_current_operands_def] >>
  metis_tac[rename_current_outputs_length]
QED

Triviality rename_current_inst_prefix_rewrite:
  rename_current_inst s rs i = (rs',s',j) ==> prefix_rewrite i [j]
Proof
  strip_tac >> drule rename_current_inst_opcode >> simp[no_param_insts_def] >>
  metis_tac[rename_current_param_at]
QED

Triviality rename_current_insts_canonical:
  !is s rs rs' s' js.
    rename_current_block_insts s rs is = (rs',s',js) ==>
    ?parts. js = FLAT parts /\ LIST_REL prefix_rewrite is parts
Proof
  Induct >> simp[rename_current_block_insts_def] >> rpt gen_tac >>
  pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule rename_current_inst_prefix_rewrite >> strip_tac >>
  rename1 `rename_current_inst s rs h = (rs1,s1,j)` >>
  qexists_tac `[j]::parts` >> gvs[]
QED

Overload ssa_entry_prefix[local] = ``
  \entry b. b.bb_label = entry ==>
    EVERY (\i. i.inst_opcode <> PHI) b.bb_instructions /\
    canonical_entry_params_from 0 b.bb_instructions``

Triviality ssa_entry_phi_update:
  !succs bs. EVERY (ssa_entry_prefix entry) bs ==>
    EVERY (ssa_entry_prefix entry) (update_current_succ_phis rs lbl bs succs)
Proof
  simp[update_current_succ_phis_def] >> Induct >> simp[] >>
  rpt strip_tac >> first_x_assum irule >>
  Cases_on `lookup_block h bs` >> simp[] >>
  irule EVERY_replace_block >> simp[] >>
  drule lookup_block_member_label >> strip_tac >>
  simp[] >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) x.bb_instructions /\
   canonical_entry_params_from 0 x.bb_instructions` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `MAP (\i. if i.inst_opcode <> PHI then i else i with inst_operands :=
      update_current_phi_for_pred rs lbl i.inst_operands) x.bb_instructions =
    x.bb_instructions` by
    (CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM (CONJUNCT2 MAP_ID)])) >>
     simp[MAP_EQ_f] >> fs[EVERY_MEM]) >>
  simp[]
QED

Triviality ssa_rename_entry_prefix:
  (!t s rs bs sm ctrs s' bs'.
    rename_current_blocks s rs bs sm t = (ctrs,s',bs') /\
    EVERY (ssa_entry_prefix entry) bs ==> EVERY (ssa_entry_prefix entry) bs') /\
  (!ts s ctrs stacks bs sm ctrs' s' bs'.
    rename_current_children s ctrs stacks bs sm ts = (ctrs',s',bs') /\
    EVERY (ssa_entry_prefix entry) bs ==> EVERY (ssa_entry_prefix entry) bs')
Proof
  ho_match_mp_tac makeSsaCurrentInductTheory.current_dom_tree_induction >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[rename_current_blocks_def, AllCaseEqs()] >>
      pairarg_tac >> gvs[] >> first_x_assum drule >> disch_then irule >>
      irule ssa_entry_phi_update >> irule EVERY_replace_block >> simp[] >>
      drule lookup_block_member_label >> strip_tac >>
      drule rename_current_block_insts_opcodes >> strip_tac >>
      drule rename_current_insts_canonical >> strip_tac >>
      gvs[EVERY_MEM] >> rpt strip_tac >>
      rename1 `MEM b bs` >>
      `EVERY (\i. i.inst_opcode <> PHI) b.bb_instructions /\
       canonical_entry_params_from 0 b.bb_instructions` by
        (gvs[EVERY_MEM] >> metis_tac[])
      >- (qpat_x_assum `MAP _ (FLAT parts) = _` (mp_tac o AP_TERM ``MEM PHI``) >>
          fs[MEM_MAP, EVERY_MEM] >> metis_tac[]) >>
      qspecl_then [`b.bb_instructions`, `parts`, `0`] mp_tac prefix_rewrite_canonical >>
      gvs[EVERY_MEM])
  >- simp[rename_current_blocks_def] >>
  rpt strip_tac >> gvs[rename_current_blocks_def] >> pairarg_tac >> gvs[] >>
  first_x_assum drule >> disch_then irule >>
  first_x_assum drule_all >> simp[]
QED

Triviality ssa_order_canonical:
  EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions /\
  canonical_entry_params_from 0 bb.bb_instructions ==>
  canonical_entry_params_from 0 (make_ssa_order_block bb).bb_instructions
Proof
  simp[canonical_entry_params_from_iff] >> strip_tac >>
  rename1 `bb.bb_instructions = users ++ fmp ++ retpc ++ tail_insts` >>
  `EVERY (\i. is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode)
       (users ++ fmp ++ retpc) /\
    EVERY (\i. ~is_pseudo i.inst_opcode) tail_insts` by
    (gvs[EVERY_APPEND, no_param_insts_def, EVERY_MEM, fmpStepContractTheory.is_pseudo_param_or_phi,
         is_param_opcode_iff, is_terminator_def] >> metis_tac[]) >>
  qabbrev_tac `params = users ++ fmp ++ retpc` >>
  `bb.bb_instructions = params ++ tail_insts` by simp[Abbr `params`, APPEND_ASSOC] >>
  `FILTER (\i. is_pseudo i.inst_opcode) params = params /\
   FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) params = [] /\
   FILTER (\i. is_terminator i.inst_opcode) params = [] /\
   FILTER (\i. is_pseudo i.inst_opcode) tail_insts = []` by
    (fs[FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  qexistsl_tac [`users`, `fmp`, `retpc`,
    `FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) tail_insts ++
     FILTER (\i. is_terminator i.inst_opcode) tail_insts`] >>
  simp[make_ssa_order_block_def, FILTER_APPEND_DISTRIB, no_param_insts_def,
       EVERY_APPEND, EVERY_MEM, MEM_FILTER] >>
  fs[Abbr `params`, APPEND_ASSOC, no_param_insts_def, EVERY_MEM] >> metis_tac[]
QED

Triviality ssa_make_entry_prefix:
  wf_function f /\ first_block_no_preds f /\ first_block_no_phi f /\
  canonical_param_prefix f /\ make_ssa_current_fn s f = (g,s') ==>
  canonical_entry_params_from 0 (HD g.fn_blocks).bb_instructions
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  `?b rest. f.fn_blocks = b::rest` by
    (Cases_on `f.fn_blocks` >> gvs[canonical_param_prefix_def]) >>
  `fn_entry_label f = SOME b.bb_label` by simp[fn_entry_label_def, entry_block_def] >>
  drule make_ssa_current_fn_labels >> strip_tac >>
  `!d fs. ALOOKUP (current_frontier_map f) d = SOME fs ==> ~MEM b.bb_label fs` by
    (rpt strip_tac >> imp_res_tac current_frontier_key >>
     drule_all current_frontier_not_entry >> simp[]) >>
  `EVERY (ssa_entry_prefix b.bb_label) f.fn_blocks` by
    (gvs[fn_labels_def, canonical_param_prefix_def, first_block_no_phi_def,
         EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  gvs[make_ssa_current_fn_def] >> pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  `EVERY (ssa_entry_prefix b.bb_label) bbs2` by
    (drule (CONJUNCT1 ssa_rename_entry_prefix) >> disch_then irule >>
     drule add_phi_nodes_supply_invariant >> disch_then irule >> simp[] >>
     rpt strip_tac >> IF_CASES_TAC >> gvs[insert_phi_at_block_def, current_frontier_map_def] >>
     metis_tac[]) >>
  `EVERY (ssa_entry_prefix b.bb_label)
     (simplify_current_phis_if (blocks_have_leading_phi (b::rest)) bbs2)` by
    (simp[simplify_current_phis_if_def, simplify_current_phis_def] >>
     rpt IF_CASES_TAC >> simp[EVERY_MAP, combinTheory.o_DEF, EVERY_MEM] >>
     qpat_x_assum `EVERY _ bbs2` mp_tac >>
     simp[EVERY_MEM] >> strip_tac >> qx_gen_tac `candidate` >> strip_tac >>
     first_x_assum (qspec_then `candidate` mp_tac) >> simp[] >>
     strip_tac >> strip_tac >>
     `simplify_current_phi_block candidate = candidate` by
       (irule simplify_current_phi_block_no_phi >> simp[EVERY_MEM] >> metis_tac[]) >>
     fs[]) >>
  Cases_on `simplify_current_phis_if (blocks_have_leading_phi (b::rest)) bbs2` >>
  gvs[fn_labels_def, make_ssa_order_block_label] >>
  metis_tac[ssa_order_canonical]
QED

Theorem o2_make_ssa_canonical_param_prefix:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_MakeSSA) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ canonical_param_prefix f ==>
    canonical_param_prefix out.fpo_function
Proof
  rpt strip_tac >>
  `EVERY (\b. no_param_insts b.bb_instructions) (TL f.fn_blocks)` by
    (Cases_on `f.fn_blocks` >> fs[canonical_param_prefix_def]) >>
  drule_all o2_make_ssa_no_late_params >> strip_tac >>
  fs[fn_pass_step_def, execute_configured_fn_pass_def, o1_fn_shape_at_def, AllCaseEqs()] >>
  gvs[] >> rename1 `make_ssa_current_fn s f = (g,t)` >>
  drule_all ssa_make_entry_prefix >> strip_tac >>
  drule make_ssa_current_fn_labels >> strip_tac >>
  Cases_on `f.fn_blocks` >> gvs[canonical_param_prefix_def] >>
  Cases_on `g.fn_blocks` >> gvs[fn_labels_def, canonical_param_prefix_def]
QED

Overload mm_no_label_second_add[local] = ``
  \i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l]``

Overload mm_rewrite_row_inst[local] = ``
  \i out. prefix_rewrite i out /\
    (mm_no_label_second_add i ==> EVERY mm_no_label_second_add out)``

Overload mm_rewrite_row_block[local] = ``
  \a b. (pseudos_prefix a ==> pseudos_prefix b) /\
    (canonical_entry_params_from 0 a.bb_instructions ==>
     canonical_entry_params_from 0 b.bb_instructions) /\
    (no_param_insts a.bb_instructions ==> no_param_insts b.bb_instructions) /\
    (EVERY mm_no_label_second_add a.bb_instructions ==>
     EVERY mm_no_label_second_add b.bb_instructions) /\
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) b.bb_instructions) =
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) a.bb_instructions)``

Triviality mm_row_chunks:
  LIST_REL mm_rewrite_row_inst a.bb_instructions parts /\ b.bb_instructions = FLAT parts ==>
  mm_rewrite_row_block a b
Proof
  strip_tac >>
  `LIST_REL prefix_rewrite a.bb_instructions parts` by
    (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]) >>
  rpt conj_tac
  >- (rpt strip_tac >> irule block_prefix_rewrite_pseudos >>
      qexists_tac `a` >> simp[] >> qexists_tac `parts` >> simp[])
  >- metis_tac[prefix_rewrite_canonical]
  >- metis_tac[prefix_rewrite_no_params]
  >- (qpat_x_assum `LIST_REL prefix_rewrite _ _` kall_tac >>
      simp[EVERY_FLAT, EVERY_MEM] >> fs[EVERY_MEM] >> rpt strip_tac >> fs[MEM_FLAT] >>
      drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> res_tac >> gvs[]) >>
  metis_tac[prefix_rewrite_user_count]
QED

Triviality mm_row_flat_map:
  (!i. MEM i a.bb_instructions ==> mm_rewrite_row_inst i (emit_row i)) /\
  b.bb_instructions = FLAT (MAP emit_row a.bb_instructions) ==>
  mm_rewrite_row_block a b
Proof
  strip_tac >> irule mm_row_chunks >>
  qexists_tac `MAP emit_row a.bb_instructions` >>
  fs[LIST_REL_EL_EQN, EL_MAP, EL_MEM] >> rpt strip_tac >> res_tac >> gvs[EL_MEM]
QED

Triviality mm_row_flat_supply:
  !xs s ys t.
    mm_flat_map_supply emit_row s xs = (ys,t) /\
    (!u i. MEM i xs ==> mm_rewrite_row_inst i (FST (emit_row u i))) ==>
    ?parts. LIST_REL mm_rewrite_row_inst xs parts /\ ys = FLAT parts
Proof
  Induct >> simp[mm_flat_map_supply_def] >> rpt gen_tac >>
  Cases_on `emit_row s h` >> Cases_on `mm_flat_map_supply emit_row r xs` >> simp[] >> strip_tac >> gvs[] >>
  first_assum (drule_at (Pat `mm_flat_map_supply _ _ _ = _`)) >>
  strip_tac >>
  qexists_tac `q::parts` >> gvs[] >>
  first_x_assum (qspecl_then [`s`, `h`] mp_tac) >> simp[]
QED

Triviality mm_zero_row:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  transform_block_memzero_supply dfg s bb = (cc,t) ==>
  mm_rewrite_row_block bb cc
Proof
  simp[transform_block_memzero_supply_def] >> pairarg_tac >> simp[] >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  `?parts. LIST_REL mm_rewrite_row_inst bb.bb_instructions parts /\ insts = FLAT parts` by
    (drule mm_row_flat_supply >> disch_then irule >> rpt gen_tac >> strip_tac >>
      Cases_on `is_pseudo i.inst_opcode`
      >- (`~MEM i.inst_id nop_set /\ ALOOKUP rep_map i.inst_id = NONE` by
          (irule mm_memzero_group_edits_avoids >> goal_assum (drule_at Any) >>
           rpt strip_tac >> drule_all mm_local_memzero_group_roles >>
           strip_tac >>
           `i' = i` by metis_tac[all_distinct_map_inv] >>
           gvs[is_zero_store_def, is_calldatasize_copy_def, is_pseudo_def, AllCaseEqs()]) >> simp[apply_memzero_inst_supply_def, no_param_insts_def]) >>
      simp[apply_memzero_inst_supply_def] >>
      rpt (CASE_TAC >> gvs[]) >> rpt (pairarg_tac >> gvs[]) >>
      gvs[mk_nop_from_def, mk_zero_store_inst_def, mk_calldatasize_inst_def,
          mk_memzero_calldatacopy_def, no_param_insts_def, is_param_opcode_iff, is_pseudo_def, fmpStepContractTheory.is_pseudo_param_or_phi]) >>
  mp_tac (Q.INST [`a` |-> `bb`, `b` |-> `bb with bb_instructions := insts`,
                  `parts` |-> `parts`] mm_row_chunks) >>
  simp[]
QED

Triviality mm_group_row:
  (!i. MEM i xs /\ is_pseudo i.inst_opcode ==> ~MEM i.inst_id cg.cg_inst_ids) /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode (xs,dfg,s) cg =
    (ys,g,t) ==>
  (?parts. LIST_REL mm_rewrite_row_inst xs parts /\ ys = FLAT parts) /\
  (!i. MEM i ys /\ is_pseudo i.inst_opcode ==> MEM i xs)
Proof
  simp[mm_apply_copy_group_def] >>
  Cases_on `FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs)` >> simp[]
  >- (strip_tac >> gvs[] >> qexists_tac `MAP (\i. [i]) xs` >>
      qpat_x_assum `FIND _ _ = NONE` kall_tac >>
      qpat_x_assum `!i. MEM i xs /\ _ ==> _` kall_tac >>
      conj_tac
      >- simp[LIST_REL_EL_EQN, EL_MAP, no_param_insts_def] >>
      Induct_on `xs` >> simp[]) >>
  rename1 `FIND _ _ = SOME rep` >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  qmatch_goalsub_abbrev_tac `FLAT (MAP emit_row xs)` >>
  `MEM rep xs /\ MEM rep.inst_id cg.cg_inst_ids` by
    (imp_res_tac FIND_MEM >> imp_res_tac FIND_P >> fs[MEM_REVERSE]) >>
  `EVERY (\i. ~is_pseudo i.inst_opcode /\ i.inst_opcode <> ADD) replacement` by
    (Cases_on `mode` >>
     gvs[apply_groups_inst_supply_def, mk_bulk_copy_inst_def, mk_load_inst_def,
         mk_mstore_from_load_def, mode_load_opcode_def, mode_copy_opcode_def, AllCaseEqs()] >>
     rpt strip_tac >> gvs[is_pseudo_def]) >>
  `!i. MEM i xs /\ is_pseudo i.inst_opcode ==> emit_row i = [i]` by
    (simp[Abbr `emit_row`] >> rpt strip_tac >>
     `i.inst_id <> rep.inst_id` by metis_tac[] >>
     simp[] >> metis_tac[mm_copy_group_nop_member]) >>
  `!i. emit_row i = [i] \/ EVERY (\j. ~is_pseudo j.inst_opcode /\ j.inst_opcode <> ADD) (emit_row i)` by
    (simp[Abbr `emit_row`] >> gen_tac >> rpt (IF_CASES_TAC >> gvs[mk_nop_from_def, is_pseudo_def])) >>
  conj_tac
  >- (qexists_tac `MAP emit_row xs` >> simp[LIST_REL_EL_EQN, EL_MAP] >>
      rpt strip_tac >> `MEM (EL n xs) xs` by simp[EL_MEM] >>
      Cases_on `is_pseudo (EL n xs).inst_opcode`
      >- (res_tac >> gvs[no_param_insts_def]) >>
      qpat_assum `!i. emit_row i = [i] \/ _`
        (qspec_then `EL n xs` strip_assume_tac) >>
      gvs[EVERY_MEM, no_param_insts_def, fmpStepContractTheory.is_pseudo_param_or_phi]) >>
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  qpat_assum `!i. emit_row i = [i] \/ _` (qspec_then `y` strip_assume_tac) >>
  gvs[EVERY_MEM] >> res_tac
QED

Triviality mm_group_fold_row:
  !groups bb dfg s ys g t.
    (!i cg. MEM i bb.bb_instructions /\ is_pseudo i.inst_opcode /\ MEM cg groups ==>
       ~MEM i.inst_id cg.cg_inst_ids) /\
    FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
      (bb.bb_instructions,dfg,s) groups = (ys,g,t) ==>
    mm_rewrite_row_block bb (bb with bb_instructions := ys)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid = mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode (bb.bb_instructions,dfg,s) h` >>
  PairCases_on `mid` >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_at (Pat `mm_apply_copy_group _ _ _ _ = _`) mm_group_row >>
  impl_tac >- simp[] >> strip_tac >>
  `mm_rewrite_row_block bb (bb with bb_instructions := mid0)` by
    (mp_tac (Q.INST [`a` |-> `bb`, `b` |-> `bb with bb_instructions := mid0`,
                    `parts` |-> `parts`] mm_row_chunks) >> simp[]) >>
  first_x_assum (qspecl_then [`bb with bb_instructions := mid0`, `mid1`,
                             `mid2`, `ys`, `g`, `t`] mp_tac) >>
  simp[] >> impl_tac >- metis_tac[] >> strip_tac >> gvs[] >> metis_tac[]
QED

Triviality mm_mode_row:
  mm_dfg_matches dfg (bb.bb_instructions ++ rest) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  mm_transform_mode (\m reps. apply_groups_inst_supply m [] reps) mode (bb,dfg,s) = (cc,g,t) ==>
  mm_rewrite_row_block bb cc
Proof
  strip_tac >>
  `!i cg. MEM i bb.bb_instructions /\ is_pseudo i.inst_opcode /\
           MEM cg (scan_block dfg mode bb).ss_flushed ==>
           ~MEM i.inst_id cg.cg_inst_ids` by
    (rpt strip_tac >> drule_all mm_scan_group_id_source >> strip_tac
     >- (`i' = i` by metis_tac[all_distinct_map_inv] >> gvs[is_pseudo_def])
     >- (`i' = i` by metis_tac[all_distinct_map_inv] >> Cases_on `mode` >>
         gvs[mode_copy_opcode_def, is_pseudo_def]) >>
     `dfg_get_def dfg v = SOME load` by fs[mm_dfg_matches_def, MEM_APPEND] >>
     `load = i` by metis_tac[optionTheory.SOME_11, all_distinct_map_inv] >>
     Cases_on `mode` >> gvs[mode_load_opcode_def, is_pseudo_def]) >>
  qpat_x_assum `mm_transform_mode _ _ _ = _` mp_tac >>
  simp[mm_transform_mode_def] >>
  Cases_on `FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
      (bb.bb_instructions,dfg,s) (scan_block dfg mode bb).ss_flushed` >>
  PairCases_on `r` >> simp[] >> strip_tac >> gvs[] >>
  drule_at (Pat `FOLDL _ _ _ = _`) mm_group_fold_row >> simp[]
QED

Triviality mm_phases_row:
  !phases bb dfg s cc g t.
    mm_supply_dfg_inv rest (bb.bb_instructions,dfg,s) /\
    FOLDL mm_local_phase_step (bb,dfg,s) phases = (cc,g,t) ==>
    mm_rewrite_row_block bb cc
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid = mm_local_phase_step (bb,dfg,s) h` >>
  PairCases_on `mid` >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all mm_local_phase_supply_dfg >> strip_tac >>
  `mm_rewrite_row_block bb mid0` by
    (Cases_on `h` >> fs[mm_supply_dfg_inv_def, ALL_DISTINCT_APPEND, mm_local_phase_step_def]
     >- (qpat_x_assum `_ = (mid0,mid1,mid2)` mp_tac >>
         pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
         drule_all (SIMP_RULE (srw_ss()) [] mm_zero_row) >> simp[]) >>
     drule_all (SIMP_RULE (srw_ss()) [] mm_mode_row) >> simp[]) >>
  first_x_assum (qspecl_then [`mid0`, `mid1`, `mid2`, `cc`, `g`, `t`] mp_tac) >>
  gvs[] >> metis_tac[]
QED

Triviality mm_transform_block_row:
  n < LENGTH f.fn_blocks /\ mm_supply_wf_inv s f /\
  transform_block_supply (dfg_build_function f) s (EL n f.fn_blocks) = (cc,t) ==>
  mm_rewrite_row_block (EL n f.fn_blocks) cc
Proof
  strip_tac >>
  qabbrev_tac `rest = fn_insts_blocks (TAKE n f.fn_blocks) ++
                       fn_insts_blocks (DROP (SUC n) f.fn_blocks)` >>
  `PERM (fn_insts f) ((EL n f.fn_blocks).bb_instructions ++ rest)` by
    (mp_tac (Q.INST [`p` |-> `\bb. bb.bb_instructions`, `n` |-> `n`,
                     `xs` |-> `f.fn_blocks`] (INST_TYPE [alpha |-> ``:basic_block``, beta |-> ``:instruction``] mm_flat_projection_split)) >>
     simp[Abbr `rest`, fn_insts_def, fn_insts_blocks_flat] >> disch_then SUBST1_TAC >>
     PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[PERM_APPEND_IFF, PERM_APPEND]) >>
  `mm_supply_dfg_inv rest ((EL n f.fn_blocks).bb_instructions,dfg_build_function f,s)` by
    (irule mm_supply_dfg_inv_init >> fs[mm_supply_wf_inv_def] >>
     goal_assum (drule_at Any)) >>
  qpat_x_assum `transform_block_supply _ _ _ = _` mp_tac >>
  PURE_REWRITE_TAC[mm_local_supply_prefix, mm_local_prefix_def, mm_local_prefix_state_def,
    EVAL ``TAKE 4 [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]``] >>
  qmatch_goalsub_abbrev_tac `FOLDL mm_local_phase_step _ phases` >>
  Cases_on `FOLDL mm_local_phase_step (EL n f.fn_blocks,dfg_build_function f,s) phases` >>
  PairCases_on `r` >> simp[] >> strip_tac >> gvs[] >>
  drule_all (SIMP_RULE (srw_ss()) [] mm_phases_row) >> simp[]
QED

Overload mm_rewrite_row_fn[local] = ``
  \f g. (fn_pseudos_prefix f ==> fn_pseudos_prefix g) /\
        (canonical_param_prefix f ==> canonical_param_prefix g) /\
        (EVERY mm_no_label_second_add (fn_insts f) ==>
         EVERY mm_no_label_second_add (fn_insts g)) /\
        LENGTH (fn_user_param_insts g) = LENGTH (fn_user_param_insts f)``

Triviality mm_block_rows:
  LIST_REL mm_rewrite_row_block f.fn_blocks g.fn_blocks ==> mm_rewrite_row_fn f g
Proof
  `!xs ys. LIST_REL mm_rewrite_row_block xs ys ==>
      (EVERY pseudos_prefix xs ==> EVERY pseudos_prefix ys) /\
      (EVERY (\b. no_param_insts b.bb_instructions) xs ==>
       EVERY (\b. no_param_insts b.bb_instructions) ys) /\
      (EVERY (\b. EVERY mm_no_label_second_add b.bb_instructions) xs ==>
       EVERY (\b. EVERY mm_no_label_second_add b.bb_instructions) ys)` by
    (Induct >> simp[] >> gen_tac >> Cases >> simp[] >>
     rpt strip_tac >> gvs[] >> metis_tac[]) >>
  simp[fn_insts_def, fn_insts_EVERY_block] >>
  Cases_on `f.fn_blocks` >> Cases_on `g.fn_blocks` >>
  simp[fn_pseudos_prefix_def, GSYM EVERY_MEM, canonical_param_prefix_def,
       fn_user_param_insts_def, fn_entry_insts_def, entry_block_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality mm_block_map_rows:
  (!b. MEM b f.fn_blocks ==> mm_rewrite_row_block b (edit b)) ==>
  mm_rewrite_row_fn f (f with fn_blocks := MAP edit f.fn_blocks)
Proof
  strip_tac >> irule mm_block_rows >>
  simp[LIST_REL_EL_EQN, EL_MAP] >> rpt strip_tac >>
  `MEM (EL n f.fn_blocks) f.fn_blocks` by simp[EL_MEM] >>
  res_tac >> gvs[]
QED

Triviality mm_index_row:
  n < LENGTH f.fn_blocks /\ mm_rewrite_row_block (EL n f.fn_blocks) cc ==>
  mm_rewrite_row_fn f (f with fn_blocks := LUPDATE cc n f.fn_blocks)
Proof
  strip_tac >> irule mm_block_rows >>
  simp[LIST_REL_EL_EQN, EL_LUPDATE] >> rpt gen_tac >> strip_tac >>
  Cases_on `n' = n` >> gvs[]
QED

Triviality mm_single_dload_row:
  wf_function f /\ MEM li (fn_insts f) /\
  find_dload_mstore_pair (dfg_build_function f) li = SOME dp ==>
  mm_rewrite_row_fn f (f with fn_blocks := MAP (transform_block_dload [dp]) f.fn_blocks)
Proof
  strip_tac >> drule find_dload_pair_dload_id >> strip_tac >>
  drule find_dload_pair_mstore_in_uses >> strip_tac >>
  `MEM use_inst (fn_insts f)` by
    (`MEM use_inst (dfg_get_uses (dfg_build_function f) out_var)` by simp[] >>
  drule dfg_build_function_uses_sound >> simp[]) >>
  irule mm_block_map_rows >> gen_tac >> disch_tac >>
  irule mm_row_flat_map >>
  qexists_tac `\i. [transform_dload_inst [dp] i]` >>
  simp[transform_block_dload_def, doSwapSimTheory.flat_map_singleton] >>
  conj_tac >~ [`MAP _ _ = MAP _ _`] >- simp[LIST_EQ_REWRITE, EL_MAP] >>
  gen_tac >> disch_tac >>
  `MEM i (fn_insts f)` by metis_tac[MEM_fn_insts] >>
  `i.inst_id = li.inst_id ==> i = li` by metis_tac[wf_function_def, fn_inst_ids_distinct_inj] >>
  `i.inst_id = use_inst.inst_id ==> i = use_inst` by
    metis_tac[wf_function_def, fn_inst_ids_distinct_inj] >>
  Cases_on `i.inst_id = li.inst_id` >> Cases_on `i.inst_id = use_inst.inst_id` >>
  gvs[transform_dload_inst_def, mk_nop_from_def, mk_dloadbytes_inst_def, no_param_insts_def,
      is_param_opcode_iff, is_pseudo_def, FIND_thm, fmpStepContractTheory.is_pseudo_param_or_phi]
QED

Triviality mm_multi_dload_row:
  wf_function f /\ MEM li (fn_insts f) /\ li.inst_opcode = DLOAD /\
  MEM store (fn_insts f) /\ store.inst_opcode = MSTORE ==>
  mm_rewrite_row_fn f (f with fn_blocks := MAP (\b. b with bb_instructions :=
    FLAT (MAP (mm_dload_multi_inst li.inst_id store.inst_id old src dst id var)
              b.bb_instructions)) f.fn_blocks)
Proof
  strip_tac >> irule mm_block_map_rows >> gen_tac >> disch_tac >>
  irule mm_row_flat_map >>
  qexists_tac `mm_dload_multi_inst li.inst_id store.inst_id old src dst id var` >>
  simp[] >> gen_tac >> disch_tac >>
  `MEM i (fn_insts f)` by metis_tac[MEM_fn_insts] >>
  `i.inst_id = li.inst_id ==> i = li` by metis_tac[wf_function_def, fn_inst_ids_distinct_inj] >>
  `i.inst_id = store.inst_id ==> i = store` by metis_tac[wf_function_def, fn_inst_ids_distinct_inj] >>
  Cases_on `i.inst_id = li.inst_id` >> Cases_on `i.inst_id = store.inst_id` >>
  gvs[mm_dload_multi_inst_def, mk_nop_from_def, mk_dloadbytes_inst_def,
      no_param_insts_def, is_param_opcode_iff, is_pseudo_def, param_inst_at_def] >>
  simp[MAP_EQ_CONS, PULL_EXISTS, AllCaseEqs()] >> metis_tac[]
QED

Overload mm_row_fresh[local] = ``
  \(i:instruction) s. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id s)``

Triviality mm_dload_row:
  n < LENGTH f.fn_blocks /\ mm_supply_wf_inv s f /\ MEM li (fn_insts f) /\
  li.inst_opcode = DLOAD /\
  mm_merge_dload mm_row_fresh n (f,s) li.inst_id = (g,t) ==>
  mm_rewrite_row_fn f g
Proof
  strip_tac >>
  `wf_function f /\ ssa_form f` by fs[mm_supply_wf_inv_def] >>
  drule_all mm_dfg_build_matches >> strip_tac >>
  `dfg_get_inst_by_id (dfg_build_function f) li.inst_id = SOME li` by fs[mm_dfg_matches_def] >>
  gvs[Once mm_merge_dload_def] >>
  Cases_on `find_dload_mstore_pair (dfg_build_function f) li` >> gvs[]
  >- (Cases_on `li.inst_operands` >> gvs[] >>
      rename1 `li.inst_operands = src::ops` >> Cases_on `ops` >> gvs[] >>
      Cases_on `li.inst_outputs` >> gvs[] >>
      rename1 `li.inst_outputs = old::outs` >> Cases_on `outs` >> gvs[] >>
      Cases_on `dfg_get_uses (dfg_build_function f) old` >> gvs[] >>
      rename1 `dfg_get_uses _ old = first::uses` >> Cases_on `uses` >> gvs[] >>
      Cases_on `FIND (\i. MEM old (operand_vars i.inst_operands))
        (EL n f.fn_blocks).bb_instructions` >> gvs[] >>
      rename1 `FIND _ _ = SOME store` >>
      Cases_on `dload_store_destination old store` >> gvs[] >>
      qpat_x_assum `_ = (g,t)` mp_tac >>
      pairarg_tac >> simp[] >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
      `store.inst_opcode = MSTORE` by fs[dload_store_destination_def, AllCaseEqs()] >>
      `MEM store (fn_insts f)` by metis_tac[MEM_fn_insts, EL_MEM, FIND_MEM] >>
      drule_all (SIMP_RULE (srw_ss()) [] mm_multi_dload_row) >> simp[]) >>
  drule_all (SIMP_RULE (srw_ss()) [] mm_single_dload_row) >> simp[]
QED

Triviality mm_dload_fold_row:
  !ids f s g t.
    n < LENGTH f.fn_blocks /\ mm_supply_wf_inv s f /\
    (!id. MEM id ids ==>
      ?li. MEM li (EL n f.fn_blocks).bb_instructions /\
           li.inst_id = id /\ li.inst_opcode = DLOAD) /\
    ALL_DISTINCT ids /\
    FOLDL (mm_merge_dload mm_row_fresh n) (f,s) ids = (g,t) ==>
    LENGTH g.fn_blocks = LENGTH f.fn_blocks /\ mm_supply_wf_inv t g /\
    mm_rewrite_row_fn f g
Proof
  Induct >- simp[] >>
  pure_rewrite_tac[FOLDL, ALL_DISTINCT, MEM] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!id. _ ==> ?li. _` (qspec_then `h` (strip_assume_tac o SIMP_RULE bool_ss [])) >>
  Cases_on `mm_merge_dload mm_row_fresh n (f,s) h` >>
  rename1 `mm_merge_dload _ _ _ _ = (mid,u)` >> gvs[] >>
  `MEM li (fn_insts f)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  drule_all_then strip_assume_tac mm_merge_dload_supply_wf >>
  drule_all_then strip_assume_tac (SIMP_RULE (srw_ss()) [] mm_dload_row) >>
  first_x_assum (qspecl_then [`mid`,`u`,`g`,`t`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED

Triviality mm_supply_step_row:
  mm_supply_wf_inv s f /\ supply_step (f,s) n = (g,t) ==>
  mm_rewrite_row_fn f g
Proof
  simp[supply_step_def] >> IF_CASES_TAC >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >> gvs[] >>
  qpat_x_assum `_ = (g,t)` mp_tac >> pairarg_tac >> simp[] >>
  Cases_on `transform_block_supply (dfg_build_function updated) s1
    (EL n updated.fn_blocks)` >>
  rename1 `transform_block_supply _ _ _ = (cc,v)` >>
  simp[] >> strip_tac >> gvs[] >>
  `LENGTH updated.fn_blocks = LENGTH f.fn_blocks /\ mm_supply_wf_inv s1 updated /\
    mm_rewrite_row_fn f updated` by
    (irule mm_dload_fold_row >>
     qexistsl_tac [`MAP (\i. i.inst_id) (FILTER (\i. i.inst_opcode = DLOAD)
                         (EL n f.fn_blocks).bb_instructions)`, `n`, `s`] >>
     simp[MEM_MAP, MEM_FILTER] >> conj_tac >- metis_tac[] >>
     fs[mm_supply_wf_inv_def, wf_function_def] >>
     metis_tac[fn_inst_ids_distinct_block, EL_MEM, sublist_ALL_DISTINCT,
               MAP_SUBLIST, FILTER_sublist]) >>
  `mm_rewrite_row_block (EL n updated.fn_blocks) cc` by
    (irule mm_transform_block_row >> simp[] >> qexistsl_tac [`s1`, `t`] >> simp[]) >>
  mp_tac (Q.INST [`f` |-> `updated`, `cc` |-> `cc`, `n` |-> `n`] mm_index_row) >>
  fs[] >> metis_tac[]
QED

Theorem mm_supply_fold_row:
  !ns f s g t.
    mm_supply_wf_inv s f /\ FOLDL supply_step (f,s) ns = (g,t) ==>
    mm_rewrite_row_fn f g
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `supply_step (f,s) h` >>
  drule_all_then strip_assume_tac supply_step_inv >>
  drule_all_then strip_assume_tac (SIMP_RULE (srw_ss()) [] mm_supply_step_row) >>
  first_x_assum (qspecl_then [`q`,`r`,`g`,`t`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality mm_step_rows:
  fn_pass_step rp (CFP_MemMerge abstract) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f ==>
  mm_rewrite_row_fn f out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, wf_ssa_def, o1_fn_shape_at_def,
       AllCaseEqs(), PULL_EXISTS, fn_pass_output_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  gvs[] >>
  `ir_supply_covers_fn s f` by
    metis_tac[lookup_unique_function_member, ir_supply_covers_unit_member] >>
  `mm_supply_wf_inv s f` by metis_tac[mm_supply_wf_inv_init] >>
  fs[transform_function_supply_fold] >>
  drule_all (SIMP_RULE (srw_ss()) [] mm_supply_fold_row) >> simp[]
QED

Theorem o2_mem_merge_pseudos_prefix:
  fn_pass_step rp (CFP_MemMerge abstract) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ fn_pseudos_prefix f ==>
  fn_pseudos_prefix out.fpo_function
Proof
  metis_tac[mm_step_rows]
QED

Theorem o2_mem_merge_canonical_param_prefix:
  fn_pass_step rp (CFP_MemMerge abstract) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ canonical_param_prefix f ==>
  canonical_param_prefix out.fpo_function
Proof
  metis_tac[mm_step_rows]
QED

Theorem o2_mem_merge_no_label_second_add:
  fn_pass_step rp (CFP_MemMerge abstract) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\
  EVERY mm_no_label_second_add (fn_insts f) ==>
  EVERY mm_no_label_second_add (fn_insts out.fpo_function)
Proof
  metis_tac[mm_step_rows]
QED
