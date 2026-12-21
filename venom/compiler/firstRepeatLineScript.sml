Theory firstRepeatLine
Ancestors
  firstRepeatSteps o2FnRowCheck o1PassContract firstRepeatAlgebraicRows
  o2RowMem2Var o2WalkDseFirstRepeat o2PassContract venomPassDispatcher
  firstRepeatPhiOrigins venomPassSchedule venomInst venomWf
  venomWeakSsaDefs wfSsaPhiFacts unitShapeDefs indexedLists list rich_list arithmetic

Triviality phi_free_covers_preds:
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) ==> fn_phis_cover_preds f
Proof
  simp[fn_phis_cover_preds_def, EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  metis_tac[]
QED

Triviality make_ssa_phi_free_input:
  all_reachable f /\ fn_defs_reach_uses f /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) ==> make_ssa_input_ok f
Proof
  simp[make_ssa_input_ok_def, fn_phi_operands_single_def_def, fn_phi_outputs_single_def_def,
       fn_phis_cover_preds_def, fn_phis_non_degenerate_def, fn_insts_def,
       EVERY_MEM, MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Theorem o2_first_repeat_line_step:
  !k rp unit s f out.
    k < 38 /\ fn_pass_step rp (EL k o2_fn_passes) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ ir_supply_inst_ok s /\
    o2_fn_row k f /\ (k = 9 ==> wf_ssa out.fpo_function) ==>
    (SUC k <= 37 ==> fn_first_repeat_preds_bounded out.fpo_function) /\
    fn_first_repeat_phis_non_degenerate out.fpo_function /\
    (2 <= SUC k /\ SUC k <= 15 ==> fn_phi_operand_defs_assign_or_phi out.fpo_function) /\
    (MEM (SUC k) [1; 9] ==> fn_nonassign_outputs_single_def out.fpo_function)
Proof
  rpt gen_tac >> strip_tac >>
  `MEM k (COUNT_LIST 38)` by simp[MEM_COUNT_LIST] >>
  pop_assum mp_tac >>
  CONV_TAC (LAND_CONV computeLib.EVAL_CONV) >>
  disch_then strip_assume_tac >>
  gvs[o2_fn_passes_def] >>
  qpat_x_assum `o2_fn_row _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [o2_fn_row_def, ssa_weak_def, Excl "isPREFIX", Excl "isPREFIX_def"]) >>
  `fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function` by
    (let
       val carries = [
         simplify_cfg_step_first_repeat_carry, first_make_ssa_step_first_repeat_carry,
         phi_elimination_step_first_repeat_carry, affine_folding_step_first_repeat_carry,
         algebraic_opt_step_first_repeat_carry, sccp_step_first_repeat_carry,
         assign_elimination_step_first_repeat_carry, mem2var_step_first_repeat_carry,
         make_ssa_with_output_ssa_step_first_repeat_carry,
         load_elimination_step_first_repeat_carry, revert_to_assert_step_first_repeat_carry,
         internal_return_forward_step_first_repeat_carry, readonly_invoke_forward_step_first_repeat_carry,
         lower_dload_step_first_repeat_carry, remove_unused_step_first_repeat_carry,
         cse_step_first_repeat_carry, concretize_memloc_step_first_repeat_carry,
         fmp_lowering_step_first_repeat_carry]
     in
       FIRST (map (fn th => drule th >> simp[] >> NO_TAC) carries @
         [drule_then assume_tac phi_free_covers_preds >>
          drule simplify_cfg_step_first_repeat_carry >> simp[] >> NO_TAC,
          drule_all_then assume_tac make_ssa_phi_free_input >>
          drule first_make_ssa_step_first_repeat_carry >> simp[] >> NO_TAC,
          qpat_x_assum `fn_pass_step _ (CFP_DeadStoreElimination _) _ _ _ _` mp_tac >>
          simp[fn_pass_step_def, execute_configured_fn_pass_def, AllCaseEqs()] >>
          strip_tac >> gvs[fn_pass_output_def, o1_fn_shape_at_def] >>
          irule (SPEC_ALL dse_first_repeat_function) >> simp[]])
     end) >>
  simp[] >>
  let
    val origins = [
      first_make_ssa_step_phi_operand_origins, make_ssa_step_phi_operand_origins,
      phi_elimination_step_phi_operand_origins, affine_folding_step_phi_operand_origins,
      algebraic_opt_step_phi_operand_origins, sccp_step_phi_operand_origins,
      simplify_cfg_step_phi_operand_origins, assign_elimination_step_phi_operand_origins,
      simplify_cfg_step_nonassign_outputs]
  in
    FIRST (map (fn th => drule_all_then ACCEPT_TAC th) origins @
      [fs[wf_ssa_def, Excl "isPREFIX", Excl "isPREFIX_def"] >> drule_then assume_tac m2v_row_fresh_names_disjoint >>
       drule_all_then ACCEPT_TAC mem2var_step_phi_operand_origins])
  end
QED
