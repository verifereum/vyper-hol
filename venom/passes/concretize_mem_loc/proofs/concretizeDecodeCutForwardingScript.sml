Theory concretizeDecodeCutForwarding
Ancestors
  concretizePtrHistoryCoverage concretizePtrPairedPrefix concretizePtrChronologicalHistory
  concretizePtrStructuralTrace concretizePtrStructuralTranscript concretizePtrRevertHistory
  concretizePtrOperationalOpcodes
  decodeAbortDefs ptrDiscipline contextCodegenRel o1PassContract venomWf venomInst
  venomExecProofs list rich_list arithmetic

Theorem decode_abort_prefix_outside_forwarding_window[local]:
  decode_abort_prefix_at bb s /\ revert_forward_pair bb i j /\
  i <= s.vs_inst_idx /\ s.vs_inst_idx <= j ==> F
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `revert_forward_pair _ _ _`
    (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
  `j < LENGTH bb.bb_instructions /\
   (EL j bb.bb_instructions).inst_opcode = REVERT /\
   (EL i bb.bb_instructions).inst_opcode = RETURNDATACOPY` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `!k. i <= k /\ k <= j ==>
    MEM (EL k bb.bb_instructions).inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]` by
    (rpt strip_tac >> Cases_on `k = i` >- simp[] >>
     Cases_on `k = j` >- simp[] >>
     `i < k /\ k < j /\ k < LENGTH bb.bb_instructions` by decide_tac >>
     first_x_assum (qspecl_then [`k`,`EL k bb.bb_instructions`] mp_tac) >>
     simp[get_instruction_def]) >>
  `MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
     [RETURNDATACOPY; ASSIGN; REVERT]` by simp[] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  `pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s` by
    (qpat_x_assum `MEM _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
     gvs[decode_abort_prefix_at_def]) >>
  drule decodeAbortDefsTheory.pure_decode_run_first_fault_prefix >>
  disch_then (qx_choosel_then [`k`, `states`] strip_assume_tac) >>
  `(EL k (DROP s.vs_inst_idx bb.bb_instructions)).inst_opcode = ASSERT` by
    fs[decode_fault_at_def] >>
  `s.vs_inst_idx + k < LENGTH bb.bb_instructions` by fs[LENGTH_DROP] >>
  `i <= s.vs_inst_idx + k` by decide_tac >>
  Cases_on `s.vs_inst_idx + k <= j`
  >- (qpat_x_assum `!k. _ ==> MEM _ _` (qspec_then `s.vs_inst_idx + k` mp_tac) >>
      simp[] >> fs[EL_DROP, ADD_COMM] >> gvs[]) >>
  `j - s.vs_inst_idx < k /\ (j - s.vs_inst_idx) + s.vs_inst_idx = j` by decide_tac >>
  first_x_assum (qspec_then `j - s.vs_inst_idx` mp_tac) >>
  simp[EL_DROP, pure_decode_opcode_def, operand_only_opcode_def]
QED

Theorem ptr_chrono_history_forwarding_or_safe[local]:
  !vs C h a. ptr_chrono_history vs C h a ==>
  EVERY (\g. ALL_DISTINCT (fn_labels g)) C.ctx_functions ==>
  EVERY (\x. ~in_revert_forward x.po_fn x.po_state) h \/
  in_revert_forward a.po_fn a.po_state \/
  (?bb i j. lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
    revert_forward_pair bb i j /\ i < a.po_state.vs_inst_idx /\ a.po_state.vs_inst_idx <= j)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `EVERY (\x. ~in_revert_forward x.po_fn x.po_state) h` >> simp[] >>
  Cases_on `in_revert_forward a.po_fn a.po_state` >> simp[] >>
  `?i. i < LENGTH h /\ in_revert_forward (EL i h).po_fn (EL i h).po_state` by
    (qpat_assum `~EVERY _ h` mp_tac >> PURE_REWRITE_TAC [EVERY_EL] >> metis_tac[]) >>
  rename1 `i < LENGTH h` >>
  drule ptr_chrono_history_end >> strip_tac >>
  `EL (LENGTH h - 1) h = a` by metis_tac[LAST_EL, PRE_SUB1] >>
  `i < LENGTH h - 1` by
    (CCONTR_TAC >> `i = LENGTH h - 1` by decide_tac >> gvs[]) >>
  `ALL_DISTINCT (fn_labels (EL i h).po_fn)` by
    (`ptr_observation_reachable vs C (EL i h)` by
       (drule ptr_chrono_history_reachable >> simp[EVERY_EL]) >>
     fs[ptr_observation_reachable_def] >>
     drule ptr_frame_context_membership >> strip_tac >>
     qpat_assum `EVERY (\g. ALL_DISTINCT (fn_labels g)) C.ctx_functions`
       (mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
     disch_then (qspec_then `(EL i h).po_fn` mp_tac) >> asm_simp_tac bool_ss []) >>
  `?bb p q. lookup_block (EL i h).po_state.vs_current_bb (EL i h).po_fn.fn_blocks = SOME bb /\
    revert_forward_pair bb p q /\
    p <= (EL i h).po_state.vs_inst_idx /\ (EL i h).po_state.vs_inst_idx <= q` by
    (gvs[in_revert_forward_def, revert_forward_at_def] >>
     metis_tac[revert_forward_pair_def, LESS_OR_EQ]) >>
  `i + (LENGTH h - 1 - i) = LENGTH h - 1 /\ 0 < LENGTH h - 1 - i` by decide_tac >>
  drule ptr_revert_history_interval >> ntac 5 (disch_then drule) >>
  disch_then (qspec_then `LENGTH h - 1 - i` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem ptr_paired_memory_decode_no_forwarding:
  o1_ctx_shape C /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
  EVERY (\n. ~in_revert_forward (EL n h).po_fn (EL n h).po_state) done
Proof
  strip_tac >>
  drule ptr_paired_memory_samples >> strip_tac >>
  drule ptr_paired_memory_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_source >> strip_tac >>
  `EVERY (\g. ALL_DISTINCT (fn_labels g)) C.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, wf_function_def, EVERY_MEM] >>
  fs[decode_stop_def, in_decode_abort_prefix_def] >>
  drule_all ptr_chrono_history_forwarding_or_safe >> strip_tac
  >- (fs[ptr_paired_samples_def, ptr_sample_list_def, EVERY_EL] >> metis_tac[])
  >- (qpat_x_assum `in_revert_forward _ _`
        (strip_assume_tac o REWRITE_RULE [in_revert_forward_def, revert_forward_at_def]) >>
      gvs[] >~ [`revert_forward_pair bb a.po_state.vs_inst_idx j`] >-
        (`a.po_state.vs_inst_idx < j` by fs[revert_forward_pair_def] >>
         mp_tac (Q.INST [`s` |-> `a.po_state`, `i` |-> `a.po_state.vs_inst_idx`]
                        decode_abort_prefix_outside_forwarding_window) >> simp[]) >>
      `j < a.po_state.vs_inst_idx` by fs[revert_forward_pair_def] >>
      mp_tac (Q.INST [`s` |-> `a.po_state`, `i` |-> `j`, `j` |-> `a.po_state.vs_inst_idx`]
                     decode_abort_prefix_outside_forwarding_window) >> simp[]) >>
  gvs[] >>
  mp_tac (Q.INST [`s` |-> `a.po_state`] decode_abort_prefix_outside_forwarding_window) >> simp[]
QED
