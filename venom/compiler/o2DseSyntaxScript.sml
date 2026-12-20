Theory o2DseSyntax
Ancestors
  o1PassContract o1ContractLowerDload o1ContractLowerDloadStage lowerDloadDefs
  venomPassSchedule venomPassDispatcher venomInst venomWf venomWfProps
  removeUnusedDefs removeUnusedProofs removeUnusedStructProofs
  deadStoreElimDefs deadStoreElimStructure passTransform passSharedDefs
  passSimulationProps indexedLists cfgNormBase venomExecProofs While list

Theorem lower_dload_stage_no_dload_from_inst_wf:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  EVERY fn_inst_wf C.ctx_functions /\
  MEM g C'.ctx_functions /\ MEM inst (fn_insts g) ==>
  inst.inst_opcode <> DLOAD /\ inst.inst_opcode <> DLOADBYTES
Proof
  strip_tac >>
  qpat_x_assum `ctx_pass_stage _ _ _ _ _` mp_tac >>
  simp[ctx_pass_stage_def] >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, AllCaseEqs(),
      fn_pass_output_def] >>
  drule_all lower_dload_function_supply_member >> strip_tac >>
  `inst_wf i` by
    (fs[EVERY_MEM, fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[]) >>
  drule_all lower_dload_inst_supply_no_dload >> simp[EVERY_MEM] >>
  disch_then drule >> simp[]
QED

Theorem remove_unused_function_preserves_inst_property[local]:
  EVERY property (fn_insts fn) ==>
  EVERY property (fn_insts (remove_unused_function fn))
Proof
  strip_tac >>
  simp[remove_unused_function_instance, remove_unused_function_with_def] >>
  Cases_on `remove_unused_iterate_with remove_unused_must_preserve_op fn` >>
  simp[] >>
  qspecl_then
    [`\f. remove_unused_single_pass_with remove_unused_must_preserve_op f <> f`,
     `remove_unused_single_pass_with remove_unused_must_preserve_op`, `fn`]
    mp_tac
    (OWHILE_INV_IND |> INST_TYPE [alpha |-> ``:ir_function``]
      |> Q.INST [`P` |-> `\f. EVERY property (fn_insts f)`]) >>
  simp[remove_unused_single_pass_with_every] >>
  disch_then irule >> gvs[remove_unused_iterate_with_def]
QED

Theorem remove_unused_stage_no_dload:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  (!g inst. MEM g C.ctx_functions /\ MEM inst (fn_insts g) ==>
    inst.inst_opcode <> DLOAD /\ inst.inst_opcode <> DLOADBYTES) /\
  MEM g C'.ctx_functions /\ MEM inst (fn_insts g) ==>
  inst.inst_opcode <> DLOAD /\ inst.inst_opcode <> DLOADBYTES
Proof
  strip_tac >>
  qpat_x_assum `ctx_pass_stage _ _ _ _ _` mp_tac >>
  simp[ctx_pass_stage_def] >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, AllCaseEqs(),
      fn_pass_output_def] >>
  rename1 `MEM src C.ctx_functions` >>
  `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
        (fn_insts src)` by (simp[EVERY_MEM] >> metis_tac[]) >>
  drule remove_unused_function_preserves_inst_property >>
  simp[EVERY_MEM] >> disch_then drule >> simp[]
QED

Theorem dse_single_pass_preserves_no_dload:
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
    (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
    (fn_insts (dse_single_pass dead_ids space fn))
Proof
  simp[EVERY_MEM, dse_single_pass_def, function_map_transform_def,
       block_map_transform_def, fn_insts_def, fn_insts_blocks_flat,
       MEM_FLAT, MEM_MAP] >>
  rpt strip_tac >> gvs[MEM_MAP] >>
  rename1 `MEM bb fn.fn_blocks` >>
  rename1 `MEM orig bb.bb_instructions` >>
  Cases_on `orig.inst_id IN dead_ids /\ is_memory_def_opcode space orig.inst_opcode` >>
  gvs[dse_inst_def, mk_nop_inst_def] >> metis_tac[]
QED

Theorem dse_block_succs:
  bb_succs (block_map_transform (dse_inst dead_ids space) bb) = bb_succs bb
Proof
  rewrite_tac[block_map_transform_def, GSYM MAPi_EQ_MAP] >>
  irule mapi_transform_bb_succs >>
  simp[dse_inst_is_terminator] >> rpt strip_tac >>
  simp[dse_inst_def] >> metis_tac[memory_def_opcode_not_terminator]
QED

Theorem dse_cfg_and_dominates:
  fn_cfg_edge (dse_single_pass dead_ids space fn) = fn_cfg_edge fn /\
  fn_dominates (dse_single_pass dead_ids space fn) = fn_dominates fn
Proof
  `fn_cfg_edge (dse_single_pass dead_ids space fn) = fn_cfg_edge fn` by
    (simp[FUN_EQ_THM, fn_cfg_edge_def, dse_single_pass_def,
          function_map_transform_def, MEM_MAP] >>
     metis_tac[dse_block_succs, block_map_transform_label]) >>
  `fn_entry_label (dse_single_pass dead_ids space fn) = fn_entry_label fn` by
    (Cases_on `fn.fn_blocks` >>
     simp[fn_entry_label_def, entry_block_def, dse_single_pass_def,
          function_map_transform_def, block_map_transform_label]) >>
  `!p. is_fn_path (dse_single_pass dead_ids space fn) p = is_fn_path fn p` by
    (Induct >> simp[is_fn_path_def] >> gen_tac >> Cases_on `p` >>
     fs[is_fn_path_def]) >>
  simp[FUN_EQ_THM, fn_dominates_def, fn_reachable_def]
QED

Theorem dse_block_member[local]:
  MEM bb' (dse_single_pass dead_ids space fn).fn_blocks <=>
  ?bb. bb' = block_map_transform (dse_inst dead_ids space) bb /\ MEM bb fn.fn_blocks
Proof
  simp[dse_single_pass_def, function_map_transform_def, MEM_MAP]
QED

Theorem dse_block_inst_member[local]:
  MEM inst' (block_map_transform (dse_inst dead_ids space) bb).bb_instructions <=>
  ?inst. inst' = dse_inst dead_ids space inst /\ MEM inst bb.bb_instructions
Proof
  simp[block_map_transform_def, MEM_MAP]
QED

Theorem dse_def_available_at[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\ def_available_at fn bb point v /\
  (!d. MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==>
       dse_inst dead_ids space d = d) ==>
  def_available_at (dse_single_pass dead_ids space fn)
    (block_map_transform (dse_inst dead_ids space) bb)
    (OPTION_MAP (dse_inst dead_ids space) point) v
Proof
  simp[def_available_at_def] >> rpt strip_tac >>
  rename1 `MEM def_bb fn.fn_blocks` >>
  rename1 `MEM def_inst def_bb.bb_instructions` >>
  `dse_inst dead_ids space def_inst = def_inst` by
    metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  qexistsl_tac [`block_map_transform (dse_inst dead_ids space) def_bb`, `def_inst`] >>
  simp[block_map_transform_label, dse_cfg_and_dominates] >>
  rpt conj_tac
  >- (simp[dse_block_member] >> metis_tac[])
  >- (simp[dse_block_inst_member] >> metis_tac[]) >>
  strip_tac >>
  `def_bb.bb_label = bb.bb_label` by
    (qpat_x_assum `block_map_transform _ def_bb = block_map_transform _ bb`
       (mp_tac o Q.AP_TERM `\b. b.bb_label`) >>
     simp[block_map_transform_label]) >>
  `def_bb = bb` by metis_tac[same_label_same_block] >>
  gvs[] >> Cases_on `point` >> gvs[] >>
  rename1 `i < j` >>
  `i < LENGTH bb.bb_instructions` by decide_tac >>
  qexistsl_tac [`i`, `j`] >> simp[block_map_transform_def, EL_MAP]
QED

Theorem dse_single_pass_preserves_wf_ssa:
  wf_function fn /\ wf_ssa fn /\
  (!d u v. MEM d (fn_insts fn) /\ MEM u (fn_insts fn) /\
    MEM v d.inst_outputs /\ MEM (Var v) u.inst_operands ==>
    dse_inst dead_ids space d = d) ==>
  wf_ssa (dse_single_pass dead_ids space fn)
Proof
  simp[wf_ssa_def] >> strip_tac >>
  conj_tac >- metis_tac[dse_single_pass_preserves_ssa] >>
  simp_tac bool_ss [def_dominates_uses_def, dse_block_member] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `MEM _ (block_map_transform _ _).bb_instructions`
    (strip_assume_tac o REWRITE_RULE [dse_block_inst_member]) >>
  gvs[] >>
  rename1 `MEM use_bb fn.fn_blocks` >>
  rename1 `MEM use_inst use_bb.bb_instructions` >>
  `MEM use_inst (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  Cases_on `dse_inst dead_ids space use_inst = use_inst`
  >- (qpat_x_assum `def_dominates_uses fn` mp_tac >>
      simp[def_dominates_uses_def] >>
      disch_then (qspecl_then [`use_bb`, `use_inst`] mp_tac) >>
      simp[] >>
      Cases_on `use_inst.inst_opcode = PHI` >>
      simp[phi_edge_uses_wf_def, dse_cfg_and_dominates,
           block_map_transform_label] >>
      rpt strip_tac
      >- (qpat_x_assum `!pred v. _ ==> _` drule >>
          strip_tac >>
          qexists_tac `block_map_transform (dse_inst dead_ids space) pred_bb` >>
          simp[dse_cfg_and_dominates, block_map_transform_label] >>
          conj_tac >- (simp[dse_block_member] >> metis_tac[]) >>
          conj_tac >- metis_tac[pairTheory.FST] >>
          irule (SIMP_RULE (srw_ss ()) []
            (Q.INST [`point` |-> `NONE`] dse_def_available_at)) >> simp[] >>
          metis_tac[phi_pairs_mem_var]) >>
      qpat_x_assum `!v. MEM (Var v) _ ==> _` drule >> strip_tac >>
      mp_tac (Q.INST [`point` |-> `SOME use_inst`,
        `bb` |-> `use_bb`, `fn` |-> `fn`, `v` |-> `v`,
        `dead_ids` |-> `dead_ids`, `space` |-> `space`]
        dse_def_available_at) >> simp[] >> metis_tac[]) >>
  Cases_on `use_inst.inst_id IN dead_ids /\ is_memory_def_opcode space use_inst.inst_opcode` >>
  gvs[dse_inst_def, mk_nop_inst_def]
QED
