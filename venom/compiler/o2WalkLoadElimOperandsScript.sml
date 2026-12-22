Theory o2WalkLoadElimOperands
Ancestors
  loadElimDefs loadElimKeyShapeInvariant loadElimStaticGeneration
  loadElimTransferProvenance loadElimBoundaryProvenance loadElimSolverProvenance
  codegenReadyCompute cfgAnalysisProps cfgDefs venomWf venomWfProps venomInst
  venomExecProps venomExecProofs unitShapeDefs unitLabelMapIdentity o2UnitShapeDefs
  stackPlanTypes copyPhiVarOrigin finite_map relation pred_set list rich_list

Overload le_safe_operand[local] =
  ``\fn op. ~is_label_operand op /\ !v. op = Var v ==> ~retpc_var fn v``

Theorem le_generated_operand_safe[local]:
  le_configured_context ctx /\ MEM i (fn_insts fn) /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\ opaque_use_ok fn /\ ssa_form fn /\
  le_transfer_generates ctx i k op ==>
  le_safe_operand fn op
Proof
  strip_tac >> fs[le_transfer_generates_def]
  >- (gvs[is_label_operand_def] >> strip_tac >>
      fs[retpc_var_def] >> drule copy_phi_var_has_writer >>
      disch_then (qx_choose_then `writer` (map_every assume_tac o CONJUNCTS)) >>
      `writer = i` by
        (fs[fn_insts_MEM] >> metis_tac[ssa_form_output_unique, MEM]) >>
      gvs[le_configured_context_def, memory_config_def, transient_config_def,
          storage_config_def, dload_config_def, calldataload_config_def]) >>
  `MEM i.inst_opcode [MSTORE; SSTORE; TSTORE]` by
    gvs[le_configured_context_def, memory_config_def, transient_config_def,
        storage_config_def, dload_config_def, calldataload_config_def] >>
  conj_tac
  >- (fs[EVERY_MEM] >>
      qpat_x_assum `!i. MEM i (fn_insts fn) ==> inst_shape_ok_at _ i` drule >>
      fs[MEM] >> asm_simp_tac bool_ss [inst_shape_ok_at_def] >>
      simp[Once o2_label_positions_ok_def] >> simp[Once label_positions_ok_def]) >>
  rpt strip_tac >>
  `MEM (Var v) i.inst_operands` by simp[] >>
  drule_all opaque_use_ok_retpc_use >>
  gvs[retpc_use_ok_def, MEM]
QED

Theorem le_walk_singleton_operand:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ opaque_use_ok fn /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\ le_configured_context ctx /\
  fn_reachable fn lbl /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl n)) k = SOME [op] ==>
  ~is_label_operand op /\ (!v. op = Var v ==> ~retpc_var fn v)
Proof
  strip_tac >>
  fs[fn_reachable_def] >> drule rtc_to_fn_path >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  gvs[] >>
  mp_tac (Q.INST [`key` |-> `k`] (Q.SPECL [`path`,`bb`,`n`] le_static_path_singleton_generation)) >>
  impl_tac >- simp[le_analyze_accumulating_fixpoint] >>
  strip_tac >> irule le_generated_operand_safe >>
  metis_tac[fn_insts_MEM, MEM_TAKE]
QED

Theorem le_walk_boundary_operand:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ opaque_use_ok fn /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\ le_configured_context ctx /\
  fn_reachable fn lbl /\ MEM lbl (fn_labels fn) /\
  FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) lbl)) k = SOME [Var v] ==>
  ~retpc_var fn v
Proof
  strip_tac >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
    (fs[fn_labels_def, MEM_MAP] >>
     metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def]) >>
  `MEM lbl (cfg_analyze fn).cfg_dfs_pre` by
    (drule cfg_analyze_reachable_sets >> simp[EXTENSION] >>
     metis_tac[fn_reachable_cfg_analyze]) >>
  drule_all_then assume_tac le_analyze_boundary_at_exit >>
  `FLOOKUP (unwrap_load_lattice
     (df_at NONE (load_analyze ctx fn) lbl (LENGTH bb.bb_instructions))) k = SOME [Var v]` by
    metis_tac[] >>
  mp_tac (Q.INST [`n` |-> `LENGTH bb.bb_instructions`, `op` |-> `Var v`,
                  `bb` |-> `bb`, `k` |-> `k`] le_walk_singleton_operand) >>
  simp[]
QED
