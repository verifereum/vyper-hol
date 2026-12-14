Theory concretizeDecodeSuffix
Ancestors
  ptrSafeRun[qualified]
  decodeStopReach[qualified]
  concretizePtrLifetime concretizePtrChronologicalHistory
  frameJointRevert contextCodegenRel ptrDiscipline decodeAbortDefs
  venomExecSemantics venomInst venomState venomInstProofs1 venomInstProofs3
  venomMemProofs oracleExecProps opcodeClass codegenRel venomEffects
  finite_map pred_set list rich_list arithmetic

Theorem ptr_chrono_decode_abort_successor_fields:
  ptr_chrono_step C a b /\ ALL_DISTINCT (fn_labels a.po_fn) /\
  lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
  decode_abort_prefix_at bb a.po_state ==>
  lookup_block b.po_state.vs_current_bb b.po_fn.fn_blocks = SOME bb /\
  pure_decode_run (DROP b.po_state.vs_inst_idx bb.bb_instructions) b.po_state /\
  b.po_state.vs_fmp = a.po_state.vs_fmp /\
  b.po_state.vs_initial_fmp = a.po_state.vs_initial_fmp
Proof
  strip_tac >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (qpat_x_assum `ptr_chrono_step C a b` mp_tac >>
     simp[Once ptr_chrono_step_cases, ptr_observe_def] >>
     strip_tac >> gvs[]) >>
  drule_all forwarding_active_lookup >> strip_tac >>
  drule_all decodeStopReachTheory.decode_abort_window >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_terminator a.po_inst.inst_opcode /\ a.po_inst.inst_opcode <> INVOKE` by
    gvs[pure_decode_opcode_def, operand_only_opcode_def, is_terminator_def] >>
  qpat_x_assum `ptr_chrono_step C a b` mp_tac >>
  simp[Once ptr_chrono_step_cases, ptr_observe_def] >>
  strip_tac >> gvs[step_inst_non_invoke] >>
  imp_res_tac opcodeClassTheory.step_inst_base_no_intret >> gvs[] >>
  drule step_inst_base_preserves_all >> simp[] >> strip_tac >>
  `s'.vs_fmp = s.vs_fmp` by
    (irule step_inst_base_preserves_fmp_ordinary >> qexists_tac `inst` >>
     gvs[pure_decode_opcode_def, operand_only_opcode_def,
         is_alloca_op_def, is_ext_call_op_def, is_terminator_def]) >>
  `s'.vs_initial_fmp = s.vs_initial_fmp` by
    metis_tac[ctxLookupAgreeHelpersTheory.step_inst_base_initial_fmp] >>
  simp[] >> metis_tac[decodeAbortDefsTheory.pure_decode_take_prefix]
QED

Theorem ptr_chrono_decode_abort_successor:
  ptr_chrono_step C a b /\ ALL_DISTINCT (fn_labels a.po_fn) /\
  lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
  decode_abort_prefix_at bb a.po_state ==>
  lookup_block b.po_state.vs_current_bb b.po_fn.fn_blocks = SOME bb /\
  pure_decode_run (DROP b.po_state.vs_inst_idx bb.bb_instructions) b.po_state
Proof
  strip_tac >>
  drule_all ptr_chrono_decode_abort_successor_fields >> simp[]
QED

Theorem ptr_chrono_pure_decode_successor:
  ptr_chrono_step C a b /\ ALL_DISTINCT (fn_labels a.po_fn) /\
  lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
  pure_decode_run (DROP a.po_state.vs_inst_idx bb.bb_instructions) a.po_state ==>
  lookup_block b.po_state.vs_current_bb b.po_fn.fn_blocks = SOME bb /\
  pure_decode_run (DROP b.po_state.vs_inst_idx bb.bb_instructions) b.po_state
Proof
  strip_tac >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (qpat_x_assum `ptr_chrono_step C a b` mp_tac >>
     simp[Once ptr_chrono_step_cases, ptr_observe_def] >> strip_tac >> gvs[]) >>
  drule_all forwarding_active_lookup >> strip_tac >>
  drule_all decodeStopReachTheory.decode_suffix_pure_head >>
  disch_then (assume_tac o CONJUNCT1) >>
  `~MEM a.po_inst.inst_opcode [MLOAD; ILOAD; SHA3]` by
    gvs[pure_decode_opcode_def, operand_only_opcode_def] >>
  `decode_abort_prefix_at bb a.po_state` by
    gvs[decode_abort_prefix_at_def, get_instruction_def] >>
  drule_all ptr_chrono_decode_abort_successor >> simp[]
QED

Theorem ptr_chrono_decode_front:
  !vs C h a. ptr_chrono_history vs C h a ==>
  EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions /\
  EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT h) ==>
  ?bb. lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
    pure_decode_run (DROP a.po_state.vs_inst_idx bb.bb_instructions) a.po_state
Proof
  ho_match_mp_tac ptr_chrono_history_strongind >> simp[rich_listTheory.FRONT_APPEND] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `ptr_chrono_history vs C h a` >>
  `ALL_DISTINCT (fn_labels a.po_fn)` by
    (drule ptr_chrono_history_reachable >>
     simp[ptr_observation_reachable_def] >> strip_tac >>
     drule ptrSafeRunTheory.frame_reachable_functions_member >> fs[EVERY_MEM]) >>
  Cases_on `decode_stop a.po_prov a.po_taint a.po_fn a.po_state`
  >- (qpat_x_assum `decode_stop _ _ _ _` mp_tac >>
      simp[ptrDisciplineTheory.decode_stop_def, in_decode_abort_prefix_def] >>
      strip_tac >> drule_all ptr_chrono_decode_abort_successor >> metis_tac[]) >>
  `h = FRONT h ++ [a]` by
    (drule ptr_chrono_history_end >> strip_tac >>
     metis_tac[APPEND_FRONT_LAST]) >>
  `EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT h)` by
    (qpat_assum `h = FRONT h ++ [a]` (fn th =>
       qpat_x_assum `EXISTS _ h` (mp_tac o PURE_ONCE_REWRITE_RULE [th])) >>
     simp[EXISTS_APPEND]) >>
  qpat_x_assum `_ /\ _ ==> ?bb. _` (drule_all_then strip_assume_tac) >>
  drule_all ptr_chrono_pure_decode_successor >> metis_tac[]
QED
