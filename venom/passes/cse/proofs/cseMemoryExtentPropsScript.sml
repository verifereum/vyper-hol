Theory cseMemoryExtentProps
Ancestors venomMemProps venomExecSemantics venomInstProofs venomCallOracleDefs
  venomInst venomState venomEffects venomInstProofs3 opcodeClass
  venomExecProofs calleeTransport cseHistoryProps cseExecutionProps list rich_list
Libs BasicProvers

Theorem cse_call_memory_nondecreasing[local]:
 (exec_ext_call inst s gas addr value ao az ro rz static = OK t ==>
  LENGTH s.vs_memory <= LENGTH t.vs_memory) /\
 (exec_delegatecall inst s gas addr ao az ro rz = OK t ==>
  LENGTH s.vs_memory <= LENGTH t.vs_memory)
Proof
 conj_tac >> simp[exec_ext_call_def, exec_delegatecall_def, consume_call_outcome_eq] >>
 strip_tac >> gvs[AllCaseEqs(), update_var_def, write_memory_with_expansion_nondecreasing]
QED

Theorem cse_create_memory_nondecreasing[local]:
 exec_create inst s value off len salt = OK t ==>
 LENGTH s.vs_memory <= LENGTH t.vs_memory
Proof
 simp[exec_create_def, AllCaseEqs()] >> strip_tac >> gvs[update_var_def] >>
 drule extract_venom_result_memory >> simp[write_memory_with_expansion_nondecreasing]
QED

Theorem cse_step_base_memory_nondecreasing[local]:
 step_inst_base inst s = OK t ==> LENGTH s.vs_memory <= LENGTH t.vs_memory
Proof
 strip_tac >> Cases_on `~is_terminator inst.inst_opcode /\
                          ~is_alloca_op inst.inst_opcode /\
                          Eff_MEMORY NOTIN write_effects inst.inst_opcode`
 >- (fs[] >> drule_all step_inst_base_preserves_memory >> simp[]) >>
 Cases_on `inst.inst_opcode` >>
 gvs[is_terminator_def, is_alloca_op_def, write_effects_def,
     empty_effects_def, all_effects_def] >>
 qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
 simp[step_inst_base_opcode_eqs, exec_write2_def] >>
 strip_tac >> gvs[AllCaseEqs(), jump_to_def, exec_alloca_def, exec_read1_def,
     update_var_def, mcopy_def, istore_def, mstore_memory_nondecreasing,
     mstore8_memory_nondecreasing, write_memory_with_expansion_nondecreasing] >>
 FIRST [drule (cj 1 cse_call_memory_nondecreasing) >> simp[] >> NO_TAC,
        drule (cj 2 cse_call_memory_nondecreasing) >> simp[] >> NO_TAC,
        drule cse_create_memory_nondecreasing >> simp[] >> NO_TAC,
        (pairarg_tac >> gvs[] >> NO_TAC)]
QED

Theorem cse_pack_dret_memory_nondecreasing[local]:
 !pairs cursor s. LENGTH s.vs_memory <=
                  LENGTH (SND (SND (pack_dret_dynamic cursor pairs s))).vs_memory
Proof
 Induct >> simp[pack_dret_dynamic_def] >>
 Cases_on `h` >> simp[pack_dret_dynamic_def] >> rpt gen_tac >>
 pairarg_tac >> simp[] >>
 irule arithmeticTheory.LESS_EQ_TRANS >>
 qexists_tac `LENGTH (mcopy (w2n cursor) (w2n q) (w2n r) s).vs_memory` >>
 conj_tac >- simp[mcopy_def, write_memory_with_expansion_nondecreasing] >>
 first_x_assum (qspecl_then [`cursor + n2w (ceil32 (w2n r))`,
                             `mcopy (w2n cursor) (w2n q) (w2n r) s`] mp_tac) >>
 simp[]
QED

Theorem cse_step_base_return_memory_nondecreasing[local]:
 step_inst_base inst s = IntRet ir t ==> LENGTH s.vs_memory <= LENGTH t.vs_memory
Proof
 strip_tac >> drule step_inst_base_intret_opcodes >> strip_tac >>
 qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
 asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
 strip_tac >> gvs[AllCaseEqs()] >> pairarg_tac >> gvs[] >>
 qspecl_then [`pairs`, `s.vs_call_entry_fmp`, `s`] mp_tac
   cse_pack_dret_memory_nondecreasing >> simp[]
QED

Theorem cse_memory_extent_joint[local]:
 (!fuel ctx inst s t.
    (step_inst fuel ctx inst s = OK t \/ ?ir. step_inst fuel ctx inst s = IntRet ir t) ==>
    LENGTH s.vs_memory <= LENGTH t.vs_memory) /\
 (!fuel ctx bb s t.
    (exec_block fuel ctx bb s = OK t \/ ?ir. exec_block fuel ctx bb s = IntRet ir t) ==>
    LENGTH s.vs_memory <= LENGTH t.vs_memory) /\
 (!fuel ctx fn s t.
    (run_blocks fuel ctx fn s = OK t \/ ?ir. run_blocks fuel ctx fn s = IntRet ir t) ==>
    LENGTH s.vs_memory <= LENGTH t.vs_memory)
Proof
 ho_match_mp_tac run_defs_ind >> rpt conj_tac
 >- (rpt gen_tac >> strip_tac >> gen_tac >>
     Cases_on `inst.inst_opcode = INVOKE`
     >- (once_rewrite_tac[step_inst_def] >> simp[AllCaseEqs()] >>
         rpt strip_tac >> gvs[] >>
         drule setup_callee_shared_fields >> strip_tac >>
         drule bind_outputs_shared_fields >> strip_tac >>
         Cases_on `ret.iret_adopt_fmp` >>
         gvs[adopt_return_fmp_def, merge_callee_state_def]) >>
     simp[step_inst_non_invoke] >>
     metis_tac[cse_step_base_memory_nondecreasing, cse_step_base_return_memory_nondecreasing])
 >- (rpt gen_tac >> strip_tac >> gen_tac >>
     once_rewrite_tac[exec_block_def] >> simp[AllCaseEqs()] >>
     rpt strip_tac >> gvs[] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
 rpt gen_tac >> strip_tac >> gen_tac >>
 once_rewrite_tac[run_blocks_def] >> Cases_on `fuel` >> simp[] >>
 Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
 rename1 `lookup_block _ _ = SOME bb` >>
 qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
 simp[AllCaseEqs()] >>
 rpt strip_tac >> gvs[] >>
 drule eval_phis_only_updates_vs_vars >> disch_then SUBST_ALL_TAC >>
 gvs[] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem cse_step_memory_nondecreasing:
 step_inst fuel ctx inst s = OK t ==> LENGTH s.vs_memory <= LENGTH t.vs_memory
Proof
 strip_tac >> irule (cj 1 cse_memory_extent_joint) >> metis_tac[]
QED

Theorem cse_prefix_suffix_memory_nondecreasing:
 !ctx fn fuel0 s0 events phase.
 cse_prefix ctx fn fuel0 s0 events phase ==>
 !pre ev post. events = pre ++ [ev] ++ post ==>
 LENGTH (cse_event_output ev).vs_memory <= LENGTH (cse_phase_state phase).vs_memory
Proof
 ho_match_mp_tac cse_prefix_ind >> rpt conj_tac >>
 rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
 >- gvs[]
 >> Cases_on `post` using SNOC_CASES
 >> gvs[SNOC_APPEND, APPEND_ASSOC, APPEND_11,
        cse_phase_state_def, cse_event_output_def]
 >> first_x_assum (qspecl_then [`pre`, `ev`, `l`] mp_tac) >> simp[] >> strip_tac
 >- (drule eval_phis_only_updates_vs_vars >> disch_then SUBST1_TAC >> simp[])
 >> drule cse_step_memory_nondecreasing >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED
