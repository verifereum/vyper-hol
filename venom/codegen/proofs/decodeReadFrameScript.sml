(* Reconnect the planner and symbolic frame after a protected read. *)
Theory decodeReadFrame
Ancestors
  decodeReadAlias fnBlockBodyClasses fnBlockBodySteps fnFramePrefix
  fnFrameSymbolicPrefix codegenSymRel frameRel contextCodegenRel codegenRel
  venomState venomInst venomWf unitShapeDefs stackPlanGen decodeJointNonforward
  contextActiveInstProps lowerDloadPtrForward
  fnPlanLineageInventory asmSem list rich_list finite_map

Theorem decode_read_frame_advance:
  body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
    fi fn r live dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end bb ps_l h
    promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  active_inst fn i u /\ in_decode_abort_prefix fn u /\
  (i.inst_opcode = MLOAD \/ i.inst_opcode = ILOAD \/ i.inst_opcode = SHA3) /\
  i.inst_outputs = [out] /\
  generate_inst_plan live dfg cfg fn i (live_vars_at live bb.bb_label (k + 1))
    (bb_is_halting bb) (k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
    bb.bb_label ps = SOME (ops,final) /\
  fn_frame_inv unit.cu_context cpl lo fn ra rest mem0 final (update_var out w u) b /\
  b.as_pc = a.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) /\
  sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs final b bs ==>
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn
    ((update_var out w u) with vs_inst_idx := SUC u.vs_inst_idx)
    b ra rest mem0 ret srest labs bs
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all body_plan_active_inst_reloc >> strip_tac >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule_all body_plan_inv_static_reloc >> strip_tac >>
  drule body_plan_inv_facts_reloc >> strip_tac >>
  drule_all body_plan_inv_step_reloc >>
  disch_then (qx_choosel_then [`emitted_ops`,`next_plan`,`remaining_ops`]
    (map_every assume_tac o CONJUNCTS)) >>
  `emitted_ops = ops /\ next_plan = final` by
    (qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = SOME (emitted_ops,next_plan)`
       mp_tac >> simp[]) >>
  qpat_x_assum `emitted_ops = ops` SUBST_ALL_TAC >>
  qpat_x_assum `next_plan = final` SUBST_ALL_TAC >>
  qhdtm_assum `body_plan_inv_reloc`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [body_plan_inv_reloc_def]) >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> ASSIGN /\
    i.inst_opcode <> JMP /\ i.inst_opcode <> PHI /\ i.inst_opcode <> OFFSET` by
    fs[is_terminator_def] >>
  `ssa_form fn` by fs[codegen_ready_fn_def] >>
  `~in_revert_forward fn u` by metis_tac[decode_abort_prefix_not_forwarding] >>
  `!j. ~revert_forward_pair bb k j` by
    ((qpat_assum `~in_revert_forward fn u` mp_tac >>
     simp[in_revert_forward_def,revert_forward_at_def] >> (gvs[in_revert_forward_def, revert_forward_at_def]))) >>
  pure_rewrite_tac[active_frame_symbolic_plan_own_def] >>
  qexistsl [`fi`,`r`,`live`,`dfg`,`cfg`,`ch`,`growth`,`spill_base`,`lbl_ctr`,
    `fn_ops`,`ps_end`,`bb`,`ps_l`,`h`,`promised`,`ps_dfs`,`block_ops`,
    `ps_dfs_after`,`ps_after`,`prefix_ops ++ ops`,`remaining_ops`,`SUC k`,`final`,`pc0`,`pc_ret`] >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `u.vs_inst_idx = k` (rewrite_tac o single) >>
  irule body_plan_advance_core_reloc >> simp_tac bool_ss [] >>
  conj_tac >- (qpat_assum `!j. ~revert_forward_pair bb k j` ACCEPT_TAC) >>
  conj_tac
  >- (qpat_x_assum `dfg = _` SUBST_ALL_TAC >>
      `!op. MEM op (compute_operands i) /\ is_var_operand op ==>
            MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled` by
        (rpt strip_tac >> qpat_x_assum `!op. _ ==> IS_SOME _ \/ _`
           (qspec_then `op` mp_tac) >>
         Cases_on `op IN FDOM ps.ps_spilled` >>
         simp[stack_get_depth_is_some, FLOOKUP_DEF]) >>
      `!op. MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled ==>
         op <> Var out /\ normalize_operand (dfg_build_function fn) [] op <> Var out` by
        (rpt strip_tac >> qpat_x_assum `!op v. _ ==> ~MEM v _` mp_tac >>
         simp[] >> metis_tac[]) >>
      gen_tac >> disch_tac >>
      drule_at (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`)
        decode_read_preserves_aliases >>
      simp[] >> disch_then (qspecl_then [`w`, `u`, `ra`, `lo`, `at`] mp_tac) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`a`,`ps`,`u`] >>
  simp_tac bool_ss [update_var_def, venom_state_accfupds] >>
  conj_tac >- decide_tac >>
  qpat_assum `EL k bb.bb_instructions = i` (pure_rewrite_tac o single) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >-
    (qpat_assum `rest_ops = ops ++ remaining_ops` (pure_once_rewrite_tac o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >> simp[]
QED
