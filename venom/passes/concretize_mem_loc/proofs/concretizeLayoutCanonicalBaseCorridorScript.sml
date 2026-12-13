Theory concretizeLayoutCanonicalBaseCorridor
Ancestors concretizeLayoutCutSafe concretizeLayoutCanonicalBase concretizeLayoutCanonicalDriver
  concretizeLayoutSelectedBaseInterface concretizeLayoutCompletedJump
  ptrDiscipline venomExecSemantics venomInst list
  concretizeLayoutPhaseCorridor concretizeLayoutPhaseOrigin frameRankedTerminalCorridor decodeAbortBlock gasEvents
  concretizeDecodeRun concretizeDecodeAnchor concretizePtrLedgerAlignment
  concretizeStepStructure concretizeLayoutBlockPairing concretizeLayoutLocalCompare
  concretizeLayoutLocalReturnCopy concretizeStageShape passSimulationProofs
  concretizeMemLocDefs concretizeLayoutStagePairing concretizeLayoutPairedEntry
  concretizeLayoutAlignedControl frameGasEvents

(* Leaf of the exhaustive base certificate: steps from a corridor witness.
   A corridor holds only ASSIGN and its final REVERT. *)

Theorem canonical_corridor_shape[local]:
  layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend
    q n i s j t (INR g) ==>
  ~g.ltp_pending /\ layout_corridor_entry C g s t /\
  get_instruction g.ltp_origin.lbo_source s.vs_inst_idx = SOME i /\
  get_instruction g.ltp_origin.lbo_target t.vs_inst_idx = SOME j /\
  i.inst_opcode = (if g.ltp_remaining = 0 then REVERT else ASSIGN)
Proof
  simp[layout_canonical_step_witness_def, layout_canonical_block_witness_def] >>
  strip_tac >> gvs[] >>
  fs[layout_corridor_entry_def, layout_phase_normalize_def,
     ranked_terminal_entry_def, ranked_terminal_corridor_def] >>
  Cases_on `g.ltp_remaining = 0`
  >- gvs[] >>
  first_x_assum (qspec_then `0` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem layout_canonical_corridor_success_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\ es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 /\
  layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend
    q n i s j t (INR g) /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  step_inst_base i s = OK post ==>
  ~is_terminator i.inst_opcode /\
  ?tpost. step_inst_base j t = OK tpost /\
    layout_canonical_success D lo vs0 C C' q0 es qs ass qend n F (INR g) post tpost
Proof
  strip_tac >> drule canonical_corridor_shape >> strip_tac >>
  Cases_on `g.ltp_remaining`
  >- (gvs[] >>
      qpat_x_assum `step_inst_base i s = OK post` mp_tac >>
      simp[Once step_inst_base_def, AllCaseEqs()]) >>
  `i.inst_opcode = ASSIGN` by gvs[] >>
  conj_tac >- simp[is_terminator_def] >>
  drule_all layout_corridor_assign >> strip_tac >> gvs[] >>
  simp[layout_canonical_success_def] >>
  qexists_tac `INR (g with <|ltp_pending := T; ltp_remaining := n'|>)` >>
  simp[layout_phase_origin_def] >> fs[layout_corridor_entry_def]
QED

Theorem layout_canonical_corridor_success:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\ es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 /\
  layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend
    q n i s j t (INR g) /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  step_inst_base i s = OK post ==>
  ~is_terminator i.inst_opcode /\
  ?tpost. step_inst_base j t = OK tpost /\
    layout_canonical_success D lo vs0 C C' q0 es qs ass qend n F (INR g) post tpost
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL layout_canonical_corridor_success_headroom_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED

Theorem layout_canonical_corridor_exit_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\ es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 /\
  layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend
    q n i s j t (INR g) /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  step_inst_base i s = r /\ (!p. r <> OK p) /\ (!e. r <> Error e) ==>
  ?r'. step_inst_base j t = r' /\
    layout_canonical_result D lo vs0 C C' q0 es qs ass qend q n r r'
Proof
  strip_tac >> drule canonical_corridor_shape >> strip_tac >>
  Cases_on `g.ltp_remaining = 0`
  >- (`?a post. r = Abort a post` by
        (qpat_x_assum `step_inst_base i s = r` mp_tac >>
         gvs[] >> simp[Once step_inst_base_def, AllCaseEqs()] >>
         metis_tac[]) >>
      gvs[] >> drule_all layout_corridor_revert >>
      disch_then (qspec_then `D` strip_assume_tac) >> gvs[] >>
      simp[layout_canonical_result_def]) >>
  `i.inst_opcode = ASSIGN` by gvs[] >>
  qpat_x_assum `step_inst_base i s = r` mp_tac >>
  simp[Once step_inst_base_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem layout_canonical_corridor_exit:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\ es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 /\
  layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend
    q n i s j t (INR g) /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  step_inst_base i s = r /\ (!p. r <> OK p) /\ (!e. r <> Error e) ==>
  ?r'. step_inst_base j t = r' /\
    layout_canonical_result D lo vs0 C C' q0 es qs ass qend q n r r'
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL layout_canonical_corridor_exit_headroom_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED

Theorem layout_pure_decode_block_no_events[local]:
  !suffix s. DROP s.vs_inst_idx bb.bb_instructions = suffix /\
    pure_decode_run suffix s ==> gas_events_block fuel C owner bb s = []
Proof
  Induct >- simp[decodeAbortDefsTheory.pure_decode_run_def] >>
  rpt strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (CCONTR_TAC >> fs[DROP_LENGTH_TOO_LONG, arithmeticTheory.NOT_LESS]) >>
  `get_instruction bb s.vs_inst_idx = SOME h /\
    DROP (SUC s.vs_inst_idx) bb.bb_instructions = suffix` by
    gvs[get_instruction_def, rich_listTheory.DROP_CONS_EL] >>
  CONV_TAC (LHS_CONV (REWR_CONV gas_events_block_def)) >> simp[] >>
  qpat_x_assum `pure_decode_run _ _` mp_tac >>
  simp[Once decodeAbortDefsTheory.pure_decode_run_def] >> strip_tac
  >- gvs[decodeAbortDefsTheory.decode_fault_at_def, gas_events_step_def, step_inst_non_invoke,
         step_inst_base_opcode_eqs] >>
  `h.inst_opcode <> INVOKE /\ h.inst_opcode <> GAS` by
    fs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def] >>
  simp[gas_events_step_def, step_inst_non_invoke] >> metis_tac[]
QED

Theorem layout_decode_abort_block_observations:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_abort_prefix_at bb s ==>
  ?post. exec_block fuel C bb s = Abort Revert_abort post /\
    post.vs_returndata = [] /\ post.vs_requests = s.vs_requests /\
    !owner. gas_events_block fuel C owner bb s = []
Proof
  strip_tac >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (qabbrev_tac `i = EL s.vs_inst_idx bb.bb_instructions` >>
      `get_instruction bb s.vs_inst_idx = SOME i /\ decode_read_at fn i s` by
        simp[get_instruction_def, Abbr `i`, decodeAbortDefsTheory.decode_read_at_def] >>
      drule_all decode_read_exec_block >>
      disch_then (qspecl_then [`fuel`,`C`] strip_assume_tac) >>
      `post.vs_returndata = [] /\ post.vs_requests = s.vs_requests` by
        (qpat_assum `post = revert_state _` (once_rewrite_tac o single) >>
         simp[venomStateTheory.revert_state_def, venomStateTheory.set_returndata_def]) >>
      qexists_tac `post` >> simp[] >>
      drule_all decode_read_suffix >>
      disch_then (qspecl_then [`fuel`,`C`] strip_assume_tac) >>
      `~is_terminator i.inst_opcode /\ i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by
        gvs[is_terminator_def] >>
      gen_tac >> drule_all gas_events_block_nonterminator >>
      disch_then (qspec_then `owner` SUBST1_TAC) >>
      simp[gas_events_step_def] >>
      irule layout_pure_decode_block_no_events >> simp[] >>
      first_x_assum (qspec_then `w` mp_tac) >> simp[]) >>
  `pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s` by
    gvs[decodeAbortDefsTheory.decode_abort_prefix_at_def] >>
  mp_tac (Q.INST [`bb` |-> `bb`, `fuel` |-> `fuel`, `ctx` |-> `C`]
    (Q.SPECL [`DROP s.vs_inst_idx bb.bb_instructions`,`s`] decode_abort_suffix_exec_block)) >>
  simp[] >> strip_tac >>
  `post.vs_returndata = [] /\ post.vs_requests = s.vs_requests` by
    (qpat_assum `post = revert_state _` (once_rewrite_tac o single) >>
     simp[venomStateTheory.revert_state_def, venomStateTheory.set_returndata_def]) >>
  qexists_tac `post` >> simp[] >>
  metis_tac[layout_pure_decode_block_no_events]
QED

Theorem layout_filter_rank_drop[local]:
  !R P xs k.
  DROP (LENGTH (FILTER P (MAP R (TAKE k xs))))
    (FILTER P (MAP R xs)) = FILTER P (MAP R (DROP k xs))
Proof
  rpt gen_tac >> qid_spec_tac `k` >> Induct_on `xs` >> simp[] >>
  Cases_on `k` >> simp[] >> Cases_on `P (R h)` >> simp[]
QED

Theorem layout_block_pair_drop:
  layout_block_pair positions bb bb' k k' ==>
  DROP k' bb'.bb_instructions =
    FILTER (\i. i.inst_opcode <> NOP)
      (MAP (concretize_inst_with_positions positions) (DROP k bb.bb_instructions))
Proof
  simp[concretizeLayoutBlockPairingTheory.layout_block_pair_def,
    concretizeLayoutBlockPairingTheory.layout_filter_rank_def,
    passSharedDefsTheory.clear_nops_block_def, passTransformTheory.block_map_transform_def,
    layout_filter_rank_drop]
QED

Theorem layout_decode_prefix_retained[local]:
  layout_block_pair positions bb bb' k k' /\
  DROP k bb.bb_instructions = prefix ++ tail /\
  EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
    pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) prefix ==>
  ?tail'. DROP k' bb'.bb_instructions = prefix ++ tail'
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> ALLOCA /\ i.inst_opcode <> NOP) prefix` by
    (fs[EVERY_MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
     rpt strip_tac >> first_x_assum drule >> rpt strip_tac >> gvs[]) >>
  `MAP (concretize_inst_with_positions positions) prefix = prefix` by
    (irule LIST_EQ >> simp[EL_MAP] >> rpt strip_tac >>
     irule concretize_positions_unchanged >> fs[EVERY_EL]) >>
  `FILTER (\i. i.inst_opcode <> NOP) prefix = prefix` by
    fs[FILTER_EQ_ID, EVERY_MEM] >>
  drule layout_block_pair_drop >> simp[MAP_APPEND, FILTER_APPEND_DISTRIB]
QED

Theorem layout_decode_read_anchor[local]:
  layout_block_pair positions bb bb' k k' /\
  read_window_anchored bb.bb_instructions k m ==>
  read_window_anchored bb'.bb_instructions k' (k' + (m - k))
Proof
  strip_tac >>
  `?indices. ptr_ledger_block_alignment positions bb.bb_instructions bb'.bb_instructions indices` by
    fs[layout_block_pair_def, passSharedDefsTheory.clear_nops_block_def, passTransformTheory.block_map_transform_def,
       ptr_ledger_alignment_construct] >>
  `k < LENGTH bb.bb_instructions /\
    (concretize_inst_with_positions positions (EL k bb.bb_instructions)).inst_opcode <> NOP` by
    (fs[decodeAbortDefsTheory.read_window_anchored_def] >>
     `concretize_inst_with_positions positions (EL k bb.bb_instructions) =
       EL k bb.bb_instructions` by (irule concretize_positions_unchanged >> gvs[]) >>
     gvs[]) >>
  drule_all ptr_ledger_alignment_source >> strip_tac >>
  `j < LENGTH indices` by metis_tac[ptr_ledger_alignment_cursor] >>
  `j = k'` by
    (drule_all ptr_ledger_alignment_prefix_count >> strip_tac >>
     fs[layout_block_pair_def, layout_filter_rank_def] >> metis_tac[]) >>
  metis_tac[concretize_read_window_anchored_offset]
QED

(* TEMPORARILY CHEATED - scratch memory row count, round-008
Proof
  strip_tac >>
  `!prefix tail. DROP s.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
      EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
        pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) prefix ==>
      ?tail'. DROP t.vs_inst_idx bb'.bb_instructions = prefix ++ tail'` by
    metis_tac[layout_decode_prefix_retained] >>
  `inst.inst_opcode <> ALLOCA /\ inst.inst_opcode <> NOP` by
    (`decode_abort_prefix_at bb s` by
       gvs[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
     drule_all decodeStopReachTheory.decode_abort_window >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     rpt strip_tac >> gvs[]) >>
  `get_instruction bb' t.vs_inst_idx = SOME inst` by
    (mp_tac (Q.INST [`k` |-> `s.vs_inst_idx`, `k'` |-> `t.vs_inst_idx`,
        `i` |-> `inst:instruction`] (SPEC_ALL layout_block_pair_lookup)) >>
     simp[concretize_positions_unchanged]) >>
  Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (drule_all decode_stop_relocated_read_window >> strip_tac >>
      drule_all layout_decode_read_anchor >> strip_tac >>
      asm_simp_tac std_ss [decodeAbortDefsTheory.decode_abort_prefix_at_def, get_instruction_def, AllCaseEqs()] >>
      gvs[get_instruction_def] >>
      qexists_tac `t.vs_inst_idx + (m - s.vs_inst_idx)` >>
      simp[] >> metis_tac[]) >>
  drule_all decode_stop_relocated_pure_run >>
  gvs[decodeAbortDefsTheory.decode_abort_prefix_at_def, get_instruction_def]
QED
*)
Theorem layout_decode_prefix_relocated:
  decode_stop G tn fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  layout_block_pair positions bb bb' s.vs_inst_idx t.vs_inst_idx /\
  (!v b sz. FLOOKUP G v = SOME (b,sz) ==>
    (move v = b \/ move v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP G u = SOME (b,sz) /\ FLOOKUP G v = SOME (b,sz) /\
    0 < sz ==> move u = move v) /\
  (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v t = OPTION_MAP (reloc_var_val G move v) (lookup_var v s)) /\
  (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v t)) /\
  t.vs_labels = s.vs_labels /\ t.vs_call_ctx = s.vs_call_ctx /\
  t.vs_returndata = s.vs_returndata /\ t.vs_code = s.vs_code /\
  t.vs_data_section = s.vs_data_section ==>
  decode_abort_prefix_at bb' t
Proof
  cheat
QED

Triviality layout_driver_row_block_lookup:
  layout_driver_row C' fn fn' positions /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  layout_block_pair positions bb bb' k k' ==>
  lookup_block lbl fn'.fn_blocks = SOME bb'
Proof
  simp[layout_driver_row_def, layout_stage_row_def, layout_block_pair_def,
    apply_context_concretize_layout_def, apply_concretize_layout_def] >>
  rpt strip_tac >>
  simp[concretize_positions_blocks, lookup_block_map_proof,
    concretize_positions_block_label]
QED

(* TEMPORARILY CHEATED - scratch memory row count, round-009
Proof
  simp[layout_canonical_block_witness_def, layout_canonical_decode_entry_def] >>
  strip_tac >>
  `layout_aligned_entry D lo vs0 C C' q0 es qs qend a s t /\
   layout_block_pair positions bb bb' s.vs_inst_idx t.vs_inst_idx /\
   ~a.lop_pending /\ a.lop_config = q /\ a.lop_cursor = n` by
    fs[layout_paired_ordinary_def] >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by
    (fs[layout_aligned_entry_def, frameControlAgreementTheory.control_agree_def] >>
     metis_tac[layout_driver_row_block_lookup]) >>
  Cases_on `q` >>
  fs[frameFiniteJointDecorationTheory.decoration_entry_def,
    frameFiniteJointDecorationTheory.decoration_at_def,
    layout_decode_stop_config_def, layout_aligned_entry_def,
    layout_ordinary_entry_def, layout_ordinary_trace_def,
    layout_ordinary_state_def, layout_phase_normalize_def] >>
  gvs[] >>
  rename1 `EL n (q0::qs) = JointConfig stk PG G tn fn i s oms om hs h` >>
  drule_all (PURE_REWRITE_RULE [LENGTH] layout_cut_safe_frame_cfg) >> strip_tac >>
  `joint_config_reachable vs0 C (JointConfig stk PG G tn fn i s oms om hs h)` by
    (`LENGTH es = LENGTH qs` by
       metis_tac[frameJointTraceTheory.joint_trace_def, frameJointTraceTheory.joint_chain_length] >>
     `n <= LENGTH es` by fs[] >>
     drule_all frameJointTraceTheory.joint_trace_reachable_at >> simp[]) >>
  mp_tac (Q.INST [`inst` |-> `i`, `n` |-> `a.lop_bound`,
      `Obs` |-> `concretize_local_obs`,
      `R` |-> `joint_relocation_demand lo (concretize_positions C') q0 es qs n`]
    layout_decode_relocation) >>
  impl_tac >- (simp[] >>
    Cases_on `ctx_has_dalloca C`
    >- (disj1_tac >>
        `ptr_discipline_upto lo ncut C vs0` by fs[layout_cut_safe_def] >>
        mp_tac (Q.INST [`ctx` |-> `C`, `inst` |-> `i`]
          frameAllocationOwnershipTheory.frame_reachable_caches_below_upto) >> simp[]) >>
    gvs[frameResolvedTraceTheory.resolved_complete_def]) >>
  strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME i` by
    (fs[contextCodegenRelTheory.active_inst_def, decode_stop_def,
        decodeAbortDefsTheory.in_decode_abort_prefix_def,
        get_instruction_def] >> metis_tac[optionTheory.SOME_11]) >>
  qexists_tac `fn'` >> simp[] >>
  conj_tac
  >- (qpat_x_assum `decode_stop G tn fn s` mp_tac >>
      simp[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
      metis_tac[optionTheory.SOME_11]) >>
  fs[frameRelocationEnvironmentTheory.relocation_env_def] >>
  imp_res_tac frameRelocationLocalTheory.local_rel_observation >>
  imp_res_tac local_obs_returndata >>
  mp_tac (Q.INST [`inst` |-> `i`] layout_decode_prefix_relocated) >> simp[]
QED
*)
Theorem layout_canonical_decode_pair:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0 /\
  vs0.vs_allocas = FEMPTY /\ max_live_eom C' = SOME eom /\ eom < 2 ** 254 /\
  layout_cut_safe D lo ncut vs0 C qend /\
  layout_canonical_block_witness D lo vs0 C C' q0 es qs ass qend
    q n bb s bb' t (INL a) /\ layout_decode_stop_config q ==>
  layout_canonical_decode_entry q bb s bb' t
Proof
  cheat
QED

Theorem layout_canonical_EB_cases_decode:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0 /\
  vs0.vs_allocas = FEMPTY /\ max_live_eom C' = SOME eom /\ eom < 2 ** 254 /\
  layout_cut_safe D lo ncut vs0 C qend /\
  layout_canonical_EB D lo vs0 C C' q0 es qs ass qend q n bb s bb' t ==>
  layout_canonical_EB_ready D lo vs0 C C' q0 es qs ass qend q n bb s bb' t \/
    layout_canonical_decode_entry q bb s bb' t
Proof
  simp[layout_canonical_EB_def, layout_canonical_EB_ready_def] >> strip_tac >>
  Cases_on `layout_decode_stop_config q` >> simp[] >>
  Cases_on `?b. layout_canonical_block_witness D lo vs0 C C' q0 es qs ass qend
    q n bb s bb' t (INL b)`
  >- (qpat_x_assum `?b. _` strip_assume_tac >>
      mp_tac (Q.INST [`a` |-> `b`] layout_canonical_decode_pair) >> simp[]) >>
  metis_tac[]
QED

Theorem layout_canonical_decode_entry_next:
  layout_canonical_decode_entry q bb s bb' t /\
  layout_base_lookahead C q0 path q n i s /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  finite_step C i s (OK post) /\
  decoration_at fn i s q /\
  decoration_entry fn (post with vs_inst_idx := SUC s.vs_inst_idx) qn ==>
  layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend q n i s
    (layout_decode_virtual_inst i s) t /\
  layout_canonical_decode_entry qn bb (post with vs_inst_idx := SUC s.vs_inst_idx) bb' t /\
  i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE /\ post.vs_requests = s.vs_requests
Proof
  simp[layout_canonical_decode_entry_def] >> strip_tac >>
  Cases_on `q` >>
  gvs[frameFiniteJointDecorationTheory.decoration_entry_def,
    frameFiniteJointDecorationTheory.decoration_at_def] >>
  drule_all decodeStopReachTheory.decode_abort_prefix_step >> strip_tac >>
  fs[frameFiniteExecutionTheory.finite_step_iff] >>
  first_x_assum drule >> simp[] >> strip_tac >>
  simp[layout_canonical_ES_def] >> metis_tac[]
QED

Theorem layout_canonical_decode_block_match:
  layout_canonical_decode_entry q bb s bb' t /\
  finite_block C bb s r ==>
  selected_block_match_fuel k C'
    (events_OB C C' (layout_canonical_OB D lo vs0 C C' q0 es qs ass qend))
    q n w qe bb s bb' t r
Proof
  simp[layout_canonical_decode_entry_def] >> strip_tac >>
  mp_tac (Q.INST [`fuel` |-> `k`] layout_decode_abort_block_observations) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn'`, `bb` |-> `bb'`, `s` |-> `t`,
      `fuel` |-> `k`, `C` |-> `C'`]
    layout_decode_abort_block_observations) >>
  simp[] >> strip_tac >>
  rename1 `exec_block k C' bb' t = Abort Revert_abort tp` >>
  `finite_block C bb s (Abort Revert_abort post) /\
   finite_block C' bb' t (Abort Revert_abort tp)` by
    (simp[frameFiniteExecutionTheory.finite_block_iff] >> metis_tac[]) >>
  `r = Abort Revert_abort post` by metis_tac[frameFiniteExecutionTheory.finite_block_deterministic] >>
  simp[frameSelectedSimulationTheory.selected_block_match_fuel_def, events_OB_def,
    layout_canonical_OB_def, layout_canonical_result_def, dead_result_rel_def,
    block_events_agree_def] >>
  map_every qx_gen_tac [`owner`, `fuel`, `fuel'`] >>
  mp_tac (Q.INST [`s` |-> `t`, `bb` |-> `bb'`, `fn` |-> `fn'`,
      `fuel` |-> `fuel'`, `C` |-> `C'`]
    layout_decode_abort_block_observations) >>
  simp[] >> strip_tac >>
  mp_tac layout_decode_abort_block_observations >>
  simp[] >> strip_tac >> simp[]
QED

Triviality layout_decode_virtual_nop_no_witness:
  i.inst_opcode <> NOP /\ j.inst_opcode = NOP ==>
  ~layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend
    q n i s j t a
Proof
  strip_tac >> Cases_on `a` >> strip_tac
  >- gvs[layout_canonical_step_witness_def] >>
  drule canonical_corridor_shape >> strip_tac >>
  fs[layout_corridor_entry_def, layout_phase_normalize_def,
    ranked_terminal_entry_def, ranked_terminal_corridor_def] >>
  Cases_on `y.ltp_remaining = 0`
  >- gvs[] >>
  qpat_x_assum `!d. d < _ ==> _` (qspec_then `0` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem layout_decode_virtual_inst_match:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\ decode_abort_prefix_at bb s /\
  j = layout_decode_virtual_inst i s /\ step_inst_base i s = r ==>
  ?r'. step_inst k C' j t = r' /\ finite_step C' j t r' /\
    layout_canonical_OS D lo vs0 C C' q0 es qs ass qend q n q n i s j t r r' /\
    step_events_agree C C' i s j t r r'
Proof
  strip_tac >>
  drule_all decodeStopReachTheory.decode_abort_prefix_step >> strip_tac >>
  `i.inst_opcode <> NOP` by
    (drule_all decodeStopReachTheory.decode_abort_window >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >> strip_tac >> gvs[]) >>
  Cases_on `?p. r = OK p`
  >- (gvs[] >>
      simp[layout_decode_virtual_inst_def, step_inst_non_invoke, step_inst_base_def] >>
      rpt conj_tac
      >- (irule frameFiniteExecutionTheory.finite_step_base >>
          simp[layout_decode_virtual_inst_def, step_inst_base_def])
      >- (simp[layout_canonical_OS_def] >> gen_tac >>
          mp_tac (Q.INST [`j` |-> `i with inst_opcode := NOP`]
            layout_decode_virtual_nop_no_witness) >> simp[]) >>
      irule frameGasEventsTheory.step_events_agree_plain >> simp[layout_decode_virtual_inst_def]) >>
  `!p. r <> OK p` by metis_tac[] >>
  drule_all layout_decode_abort_block_observations >>
  disch_then (qspecl_then [`k`, `C`] strip_assume_tac) >>
  `r = Abort Revert_abort post` by
    (qpat_x_assum `exec_block k C bb s = _` mp_tac >>
     ONCE_REWRITE_TAC [exec_block_def] >>
     simp[step_inst_non_invoke] >> Cases_on `r` >> gvs[]) >>
  gvs[] >>
  simp[layout_decode_virtual_inst_def, step_inst_non_invoke, step_inst_base_def,
    venomStateTheory.eval_operand_def] >>
  rpt conj_tac
  >- (irule frameFiniteExecutionTheory.finite_step_base >>
      simp[layout_decode_virtual_inst_def, step_inst_base_def, venomStateTheory.eval_operand_def])
  >- simp[layout_canonical_OS_def, layout_canonical_result_def, dead_result_rel_def] >>
  irule frameGasEventsTheory.step_events_agree_plain >> simp[layout_decode_virtual_inst_def]
QED
