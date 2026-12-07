(* The generated ASSERT enters the common empty-revert postamble. *)
Theory decodeSuffixAssertOwn
Ancestors
  decodeAbortDefs fnFrameSymbolicPrefix fnBlockBodySteps symFrameInstOwn
  symBodyStaticFacts symControlTerminalDischargeOwn staticAbortProtectedActualPrefix
  asmOwnProtectedTrace asmSpliceOwn asmSymSem asmSem asmIR codegenSymRel
  fnFramePrefix fnBlockBody codegenRel asmSymBridge contextCodegenRel venomExecProofs venomExecSemantics venomState venomInst
  unitShapeDefs stackPlanGen finite_map list arithmetic

Theorem decode_fault_active_exit:
  focus_s7_symbolic_context_own allow_own unit prog /\ code_labels_agree prog lo /\
  active_frame_symbolic_plan_own lo env own rp unit cplan prog fn s ast ra rest mem0
    ret srest labs0 ss /\ active_inst fn inst s /\ decode_fault_at inst s ==>
  ?n out. sym_steps_mode allow_own prog env own n ss = SymRevert out /\
          out.sym_base.as_requests = s.vs_requests /\ out.sym_base.as_returndata = []
Proof
  strip_tac >>
  fs[active_frame_symbolic_plan_own_def, focus_s7_symbolic_context_own_def] >>
  drule_all body_plan_active_inst_reloc >> strip_tac >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule body_plan_inv_facts_reloc >> strip_tac >>
  drule_all body_operands_le_16 >> strip_tac >>
  drule_all body_plan_inv_step_reloc >> strip_tac >>
  drule_all body_plan_inv_static_reloc >> strip_tac >>
  drule body_plan_inv_equiv_reloc >> disch_then drule >> disch_then drule >> strip_tac >>
  qhdtm_assum `body_plan_inv_reloc`
    (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_def]) >>
  `step_inst 0 unit.cu_context inst s =
    Abort Revert_abort (revert_state (set_returndata [] s))` by
    gvs[decode_fault_at_def, venomExecProofsTheory.step_inst_assert] >>
  `inst.inst_opcode = ASSERT` by fs[decode_fault_at_def] >>
  `!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)` by
    (`?c. inst.inst_operands = [c] /\ compute_operands inst = [c]` by
       (irule symInstDispatchOwnTheory.assertion_operand_shape >> simp[]) >>
     pop_assum strip_assume_tac >>
     qpat_x_assum `inst_shape_ok inst` (mp_tac o REWRITE_RULE [inst_shape_ok_def]) >>
     Cases_on `c` >> simp[label_positions_ok_def, stackPlanTypesTheory.is_label_operand_def]) >>
  `source_memory_reads_disjoint cplan inst s /\
   context_source_memory_writes_disjoint cplan inst s` by
    simp[source_memory_reads_disjoint_def, source_memory_read_ranges_def,
         context_source_memory_writes_disjoint_def, source_memory_write_ranges_def] >>
  `fn_shape_ok fn` by fs[unit_shape_ok_def, EVERY_MEM] >>
  `MEM (AsmLabel "revert") prog` by
    metis_tac[symBodyStaticFactsTheory.placed_revert_sym_code_label] >>
  `?off dest. FLOOKUP lo "revert" = SOME off /\ off < dimword (:256) /\
      FLOOKUP (build_offset_to_pc prog) off = SOME dest /\
      asm_block_at prog dest (execute_plan cplan.cp_initial_fmp revert_postamble)` by
    (qexistsl [`roff`, `rpc`] >> simp[]) >>
  drule_at (Pat `generate_inst_plan`)
    (SPEC_ALL sym_abort_frame_sim_deep_own |>
     Q.INST [`fuel` |-> `0`]) >>
  disch_then (drule_at (Pat `sym_frame_inv_own`)) >>
  disch_then (drule_at (Pat `generated_plan_state_wf_marked`)) >>
  disch_then (drule_at (Pat `MEM _ _.cp_regions`)) >>
  disch_then (drule_at (Pat `asm_block_at`)) >>
  disch_then (drule_at (Pat `code_labels_agree`)) >>
  simp[] >> disch_then (drule_at (Pat `fn_frame_inv`)) >>
  disch_then (qspec_then `allow_own` mp_tac) >>
  simp[] >> (impl_tac >-
    (qpat_assum `dfg = dfg_build_function fn` SUBST_ALL_TAC >>
     rpt strip_tac >> qpat_assum `!op at. _ ==> operand_val _ _ _ = _`
       (qspecl_then [`op`, `at`] mp_tac) >> simp[])) >>
  disch_then (qx_choosel_then [`n`, `out`] strip_assume_tac) >>
  `asm_sym_rel_own lo prog env own ast ss` by fs[sym_frame_inv_own_def] >>
  drule_all installed_symbolic_terminal_mode >>
  qpat_assum `asm_steps lo _ prog n ast = _` (fn th => simp[th]) >>
  Cases_on `sym_steps_mode allow_own prog env own n ss` >>
  simp[asm_result_sym_def, sym_result_rel_def] >>
  strip_tac >>
  fs[venom_asm_terminal_rel_def, revert_state_def, set_returndata_def] >>
  qexists_tac `n` >> simp[] >>
  conj_tac
  >- (pop_assum (mp_tac o AP_TERM ``asm_state_as_requests``) >>
      simp[sym_obs_def, sym_init_def]) >>
  pop_assum (mp_tac o AP_TERM ``asm_state_as_returndata``) >>
  simp[sym_obs_def, sym_init_def]
QED

Theorem decode_fault_active_exit_mode:
  focus_s7_symbolic_context_own allow_own unit prog /\ code_labels_agree prog lo /\
  (!f i l. MEM f unit.cu_context.ctx_functions /\ MEM i (fn_insts f) /\
    i.inst_opcode <> PHI /\ MEM (Label l) (compute_operands i) ==>
    IS_SOME (FLOOKUP lo l)) /\
  active_frame_symbolic_plan_own lo env own rp unit cplan prog fn s ast ra rest mem0
    ret srest labs0 ss /\ active_inst fn inst s /\ decode_fault_at inst s ==>
  ?n out. sym_steps_mode allow_own prog env own n ss = SymRevert out /\
          out.sym_base.as_requests = s.vs_requests /\ out.sym_base.as_returndata = []
Proof
  strip_tac >> drule_all decode_fault_active_exit >> disch_then ACCEPT_TAC
QED

Theorem decode_fault_active_own_exit:
  focus_s7_symbolic_context_own T unit prog /\ code_labels_agree prog lo /\
  (!f i l. MEM f unit.cu_context.ctx_functions /\ MEM i (fn_insts f) /\
    i.inst_opcode <> PHI /\ MEM (Label l) (compute_operands i) ==>
    IS_SOME (FLOOKUP lo l)) /\
  active_frame_symbolic_plan_own lo env own rp unit cplan prog fn s ast ra rest mem0
    ret srest labs0 ss /\ active_inst fn inst s /\ decode_fault_at inst s ==>
  asm_own_protected_exit prog env own s.vs_requests ss
Proof
  simp[asm_own_protected_exit_def] >>
  MATCH_ACCEPT_TAC (Q.INST [`allow_own` |-> `T`] decode_fault_active_exit_mode
    |> SIMP_RULE bool_ss [sym_steps_mode_def])
QED
