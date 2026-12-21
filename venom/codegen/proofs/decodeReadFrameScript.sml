Theory decodeReadFrame
Ancestors
  decodeReadAlias deepInstSim[qualified] fnBlockBodyClasses fnBlockBodySteps
  frameRel contextCodegenRel codegenRel fnPlanLineageInventory unitShapeDefs
  venomInstructionLookup venomState venomInst venomWf decodeAbortDefs
  stackPlanGen stackModel planExec asmSem list finite_map

Theorem read_frame_advance_at:
  body_plan_inv_reloc_at sh rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst.inst_outputs = [out] /\
  generate_inst_plan live dfg cfg fn inst (live_vars_at live bb.bb_label (k + 1))
    (bb_is_halting bb) (k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
    bb.bb_label ps = SOME (ops,final) /\
  fn_frame_inv ctx cpl lo fn ra rest mem0 final (update_var out w u) b /\
  b.as_pc = a.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) ==>
  ?remaining_ops.
    LENGTH (execute_plan cpl.cp_initial_fmp ops) <= LENGTH prog /\
    body_plan_inv_reloc_at sh rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after (prefix_ops ++ ops) remaining_ops
      (SUC k) final pc0 (update_var out w u with vs_inst_idx := SUC k)
      b ra pc_ret rest mem0
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule body_plan_inv_facts_at >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  drule_all body_plan_inv_static_at >> strip_tac >>
  drule_all body_plan_inv_step_at >>
  disch_then (qx_choosel_then [`emitted_ops`,`next_plan`,`remaining_ops`]
    (map_every assume_tac o CONJUNCTS)) >>
  `emitted_ops = ops /\ next_plan = final` by
    (qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = SOME (emitted_ops,next_plan)`
       mp_tac >>
     qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = SOME (ops,final)`
       (pure_once_rewrite_tac o single) >> simp[]) >>
  qpat_x_assum `emitted_ops = ops` SUBST_ALL_TAC >>
  qpat_x_assum `next_plan = final` SUBST_ALL_TAC >>
  qhdtm_assum `body_plan_inv_reloc_at`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [body_plan_inv_reloc_at_def]) >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> ASSIGN /\
    inst.inst_opcode <> JMP /\ inst.inst_opcode <> PHI /\
    inst.inst_opcode <> RETURNDATACOPY` by
    (qpat_assum `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` mp_tac >>
     simp_tac (srw_ss()) [NoAsms, MEM] >>
     strip_tac >> simp[is_terminator_def]) >>
  `!j. ~revert_forward_pair bb k j` by
    (simp[revert_forward_pair_def] >> metis_tac[]) >>
  `ssa_form fn` by fs[codegen_ready_fn_def] >>
  `!at. MEM at final.ps_stack \/ at IN FDOM final.ps_spilled ==>
    operand_val (frame_view fn ra (update_var out w u)) lo at =
    operand_val (frame_view fn ra (update_var out w u)) lo (normalize_operand dfg [] at)` by
    (qpat_x_assum `dfg = _` SUBST_ALL_TAC >>
     `!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
       MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled` by
       metis_tac[deepInstSimTheory.marked_operand_owned] >>
     `!op. MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled ==>
       op <> Var out /\ normalize_operand (dfg_build_function fn) [] op <> Var out` by
       (rpt strip_tac >> qpat_assum `!op v. _ ==> ~MEM v _` mp_tac >>
        simp[] >> metis_tac[]) >>
     gen_tac >> disch_tac >>
     drule_at (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`)
       decode_read_preserves_aliases >>
     simp[] >> disch_then (qspecl_then [`w`, `u`, `ra`, `lo`, `at`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[]) >>
  qexists_tac `remaining_ops` >> conj_tac
  >- (qpat_assum `asm_block_at prog a.as_pc (execute_plan _ ops)` (ACCEPT_TAC o MATCH_MP asm_block_at_length)) >>
  mp_tac (Q.INST [`vs` |-> `u`, `vs1` |-> `update_var out w u`, `as` |-> `a`,
     `i` |-> `f`, `rpolicy` |-> `rp`, `liveness` |-> `live`, `ps'` |-> `final`,
     `as1` |-> `b`, `rest'` |-> `remaining_ops`] body_plan_advance_core_at) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[update_var_def]) >>
  disch_then ACCEPT_TAC
QED

Theorem read_frame_advance_reloc:
  body_plan_inv_reloc rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst.inst_outputs = [out] /\
  generate_inst_plan live dfg cfg fn inst (live_vars_at live bb.bb_label (k + 1))
    (bb_is_halting bb) (k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
    bb.bb_label ps = SOME (ops,final) /\
  fn_frame_inv ctx cpl lo fn ra rest mem0 final (update_var out w u) b /\
  b.as_pc = a.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) ==>
  ?remaining_ops.
    LENGTH (execute_plan cpl.cp_initial_fmp ops) <= LENGTH prog /\
    body_plan_inv_reloc rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after (prefix_ops ++ ops) remaining_ops
      (SUC k) final pc0 (update_var out w u with vs_inst_idx := SUC k)
      b ra pc_ret rest mem0
Proof
  PURE_REWRITE_TAC [body_plan_inv_reloc_o1_alias_def] >> strip_tac >>
  mp_tac (Q.INST [`sh` |-> `ShapeO1`] read_frame_advance_at) >>
  asm_rewrite_tac[]
QED

Theorem decode_read_frame_advance_at:
  body_plan_inv_reloc_at sh rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  decode_read_at fn inst u /\ inst.inst_outputs = [out] /\
  generate_inst_plan live dfg cfg fn inst (live_vars_at live bb.bb_label (k + 1))
    (bb_is_halting bb) (k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
    bb.bb_label ps = SOME (ops,final) /\
  fn_frame_inv ctx cpl lo fn ra rest mem0 final (update_var out w u) b /\
  b.as_pc = a.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) ==>
  ?remaining_ops.
    LENGTH (execute_plan cpl.cp_initial_fmp ops) <= LENGTH prog /\
    body_plan_inv_reloc_at sh rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after (prefix_ops ++ ops) remaining_ops
      (SUC k) final pc0 (update_var out w u with vs_inst_idx := SUC k)
      b ra pc_ret rest mem0
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac decodeAbortDefsTheory.decode_read_at_opcode >>
  mp_tac read_frame_advance_at >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem decode_read_frame_advance_reloc:
  body_plan_inv_reloc rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  decode_read_at fn inst u /\ inst.inst_outputs = [out] /\
  generate_inst_plan live dfg cfg fn inst (live_vars_at live bb.bb_label (k + 1))
    (bb_is_halting bb) (k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
    bb.bb_label ps = SOME (ops,final) /\
  fn_frame_inv ctx cpl lo fn ra rest mem0 final (update_var out w u) b /\
  b.as_pc = a.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) ==>
  ?remaining_ops.
    LENGTH (execute_plan cpl.cp_initial_fmp ops) <= LENGTH prog /\
    body_plan_inv_reloc rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after (prefix_ops ++ ops) remaining_ops
      (SUC k) final pc0 (update_var out w u with vs_inst_idx := SUC k)
      b ra pc_ret rest mem0
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac decodeAbortDefsTheory.decode_read_at_opcode >>
  mp_tac read_frame_advance_reloc >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
