Theory concretizeLayoutCanonicalBaseCertificate
Ancestors
  o2ConcretizeSharedPilotScratch[qualified]
  concretizeLayoutCutSafe frameGasEvents concretizeMemLocDefs passSharedDefs concretizeLayoutCanonicalBaseMemory concretizeLayoutCanonicalBaseExternal
  concretizeLayoutCanonicalBaseCorridor concretizeLayoutCanonicalBaseJump
  concretizeLayoutCanonicalBaseTerminalExit concretizeLayoutCanonicalBaseAbortExit
  concretizeLayoutCanonicalBase concretizeLayoutCanonicalDeferred
  concretizeLayoutCanonicalDriver concretizeLayoutSelectedBaseInterface
  concretizeLayoutPhaseCorridor concretizeLayoutPhaseOrigin concretizeLayoutReaderContext
  concretizeLayoutPhaseRestore concretizePtrRestoreOwnership
  concretizeStepStructure frameSelectedSimulation frameFiniteExecution
  frameRankedTerminalCorridor frameRelocationCleanValueSteps
  frameRelocationScalarSteps ptrDiscipline venomWf venomExecSemantics venomInst list
  concretizePtrRow

(* The exhaustive base-step certificate for the canonical relations, from
   the closed ordinary dispatch and one leaf per remaining family. *)

Theorem layout_canonical_step_witness_not_invoke:
  layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend q n i s j t a /\
  i.inst_opcode <> INVOKE ==> j.inst_opcode <> INVOKE
Proof
  Cases_on `a` >>
  simp[layout_canonical_step_witness_def, layout_canonical_block_witness_def] >>
  strip_tac >> gvs[concretize_positions_not_invoke] >>
  gvs[layout_corridor_entry_def, ranked_terminal_entry_def,
      ranked_terminal_corridor_def, layout_phase_normalize_def] >>
  Cases_on `y.ltp_remaining` >> gvs[] >>
  first_x_assum (qspec_then `0` mp_tac) >> simp[] >> strip_tac >> gvs[]
QED

Theorem concretize_positions_gas:
  ((concretize_inst_with_positions p i).inst_opcode = GAS <=>
   i.inst_opcode = GAS) /\
  (i.inst_opcode = GAS ==> concretize_inst_with_positions p i = i)
Proof
  rw[concretize_inst_with_positions_def] >> rpt CASE_TAC >>
  gvs[mk_assign_inst_def, mk_nop_inst_def]
QED

(* The witnessed target instruction emits the same GAS events. *)
Theorem layout_canonical_step_witness_gas:
  layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend q n i s j t a ==>
  (j.inst_opcode = GAS <=> i.inst_opcode = GAS) /\
  (i.inst_opcode = GAS ==> j = i)
Proof
  Cases_on `a` >>
  simp[layout_canonical_step_witness_def, layout_canonical_block_witness_def] >>
  strip_tac >> gvs[concretize_positions_gas] >>
  gvs[layout_corridor_entry_def, ranked_terminal_entry_def,
      ranked_terminal_corridor_def, layout_phase_normalize_def] >>
  Cases_on `y.ltp_remaining` >> gvs[] >>
  first_x_assum (qspec_then `0` mp_tac) >> simp[] >> strip_tac >> gvs[]
QED

Theorem layout_canonical_result_not_error:
  layout_canonical_result D lo vs0 C C' q0 es qs ass qend qe m r r' ==>
  !e. r' <> Error e
Proof
  Cases_on `r` >> Cases_on `r'` >> simp[layout_canonical_result_def]
QED

Theorem layout_base_opcode_cases[local]:
  inst_wf i /\ i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  i.inst_opcode <> MEMTOP /\
  i.inst_opcode <> GETFMP /\ i.inst_opcode <> SETFMP /\
  i.inst_opcode <> FMP_PARAM /\ i.inst_opcode <> PHI /\
  ~MEM i.inst_opcode [MLOAD; MCOPY; ILOAD; ISTORE; CALLDATALOAD; CALLDATASIZE;
      CALLDATACOPY; CODECOPY; EXTCODECOPY; RETURNDATACOPY; DLOADBYTES; SHA3; LOG] /\
  ~MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] ==>
  MEM i.inst_opcode [NOP; ALLOCA; ASSIGN; ADD; SUB; SHL; SHR; SAR; OFFSET;
      CALLER; ADDRESS; CALLVALUE; GAS; SLOAD; TLOAD; BLOCKHASH; BLOBHASH; SSTORE;
      TSTORE; EQ; LT; GT; RETURNDATASIZE; ASSERT; ASSERT_UNREACHABLE; MSTORE;
      MSTORE8; BUMP; DALLOCA; PARAM; RETPC_PARAM; CODESIZE; DLOAD; INITIAL_FMP; BALANCE;
      SELFBALANCE; EXTCODESIZE; EXTCODEHASH] \/
   context_read0_opcode i.inst_opcode \/
   (clean_value_shape i /\ ~MEM i.inst_opcode [ADD; SUB; EQ; LT; GT])
Proof
  Cases_on `i.inst_opcode` >>
  simp[is_terminator_def, context_read0_opcode_def] >>
  simp[clean_value_shape_def, scalar_binary_opcode_def, inst_wf_def]
QED

Theorem layout_canonical_restore[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\ ctx_inst_ids_distinct C /\
  (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs0.vs_initial_fmp) /\
  layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C qend /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
  es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend
    q n i s j t (INL g) /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode = SETFMP /\ step_inst_base i s = OK post ==>
  ?k tpost. step_inst_base j t = OK tpost /\ k.lop_pending /\
    k.lop_cursor = SUC g.lop_cursor /\ k.lop_ids = g.lop_ids /\
    resolved_annotation_update g.lop_config (EL g.lop_cursor es)
      g.lop_ids g.lop_anns k.lop_anns /\
    layout_phase_ok_abort D lo vs0 C C' q0 es qs qend
      (INL g) (INL k) (OK post) (OK tpost) /\
    layout_canonical_success D lo vs0 C C' q0 es qs ass qend n F (INL g) post tpost
Proof
  strip_tac >> drule_all layout_canonical_ordinary_environment >> strip_tac >>
  `j = i` by gvs[concretize_positions_unchanged] >> gnvs[] >>
  `i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode` by
    simp[is_terminator_def] >>
  drule layout_canonical_ordinary_edge >>
  disch_then (drule_at (Pat `layout_ordinary_trace _ _ _ _ _ _ _ _`)) >>
  disch_then (qspecl_then [`post`, `i`] mp_tac) >> simp[] >> strip_tac >>
  `pre_fmp_syntax_ok fn` by (drule_all concretize_restore_syntax >> simp[]) >>
  `g.lop_cursor < LENGTH (MAP FST path)` by simp[] >>
  drule_all layout_restore_trace_step >> strip_tac >>
  qexistsl_tac [`k`, `tpost`] >> simp[] >>
  drule layout_canonical_ordinary_success >>
  disch_then (drule_at (Pat `layout_phase_ok_abort _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `step_inst_base _ _ = OK _`)) >>
  disch_then (drule_at (Pat `step_inst _ _ _ _ = OK _`)) >>
  simp[] >> metis_tac[]
QED

Theorem layout_canonical_base_nonterm_pending:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\
  (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
   code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\ layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C qend /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs0.vs_initial_fmp) /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\
  es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 /\
  layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend
    q n i s j t (INL g) /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s) /\
  ~is_terminator i.inst_opcode /\ step_inst_base i s = OK post ==>
  ?k tpost. step_inst_base j t = OK tpost /\ k.lop_pending /\
    k.lop_cursor = SUC g.lop_cursor /\ k.lop_ids = g.lop_ids /\
    resolved_annotation_update g.lop_config (EL g.lop_cursor es)
      g.lop_ids g.lop_anns k.lop_anns /\
    layout_phase_ok_abort D lo vs0 C C' q0 es qs qend
      (INL g) (INL k) (OK post) (OK tpost)
Proof
  strip_tac >>
  `MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\ fn_concretize_ptr_ok P fn` by
    (drule_all layout_canonical_ordinary_environment >> strip_tac >> simp[]) >>
  `inst_wf i` by (fs[EVERY_MEM] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = SETFMP`
  >- (drule_all layout_canonical_restore >> metis_tac[]) >>
  `i.inst_opcode <> MEMTOP /\ i.inst_opcode <> GETFMP /\ i.inst_opcode <> FMP_PARAM` by
    (drule_all fn_concretize_ptr_ok_non_setfmp >> simp[]) >>
  `i.inst_opcode <> PHI` by
    (strip_tac >> qpat_x_assum `step_inst_base i s = OK post` mp_tac >>
     simp[step_inst_base_def]) >>
  Cases_on `MEM i.inst_opcode [MLOAD; MCOPY; ILOAD; ISTORE; CALLDATALOAD; CALLDATASIZE;
      CALLDATACOPY; CODECOPY; EXTCODECOPY; RETURNDATACOPY; DLOADBYTES; SHA3; LOG]`
  >- (`i.inst_opcode = RETURNDATACOPY ==> ~in_revert_forward fn s` by metis_tac[] >>
      drule_all layout_canonical_ordinary_memory_pending >> simp[]) >>
  Cases_on `MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]`
  >- (drule_all layout_canonical_external_pending >> simp[]) >>
  drule_all layout_base_opcode_cases >> disch_tac >>
  irule layout_canonical_ordinary_nonterm_pending >>
  pure_asm_rewrite_tac[] >> metis_tac[]
QED

Theorem layout_canonical_base_nonterm_success_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C qend /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs0.vs_initial_fmp) /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\ es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 /\
  layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend
    q n i s j t a /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  ~is_terminator i.inst_opcode /\ step_inst_base i s = OK post ==>
  ?tpost. step_inst_base j t = OK tpost /\
    layout_canonical_success D lo vs0 C C' q0 es qs ass qend n F a post tpost
Proof
  strip_tac >> Cases_on `a`
  >~ [`INR g`] >- (drule_all layout_canonical_corridor_success_headroom_static >> simp[]) >>
  rename1 `INL g` >>
  `MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\ fn_concretize_ptr_ok P fn` by
    (drule_all layout_canonical_ordinary_environment >> strip_tac >> simp[]) >>
  `inst_wf i` by (fs[EVERY_MEM] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = SETFMP`
  >- (drule_all layout_canonical_restore >> metis_tac[]) >>
  `i.inst_opcode <> MEMTOP /\ i.inst_opcode <> GETFMP /\ i.inst_opcode <> FMP_PARAM` by
    (drule_all fn_concretize_ptr_ok_non_setfmp >> simp[]) >>
  `i.inst_opcode <> PHI` by
    (strip_tac >> qpat_x_assum `step_inst_base i s = OK post` mp_tac >>
     simp[step_inst_base_def]) >>
  Cases_on `MEM i.inst_opcode [MLOAD; MCOPY; ILOAD; ISTORE; CALLDATALOAD; CALLDATASIZE;
      CALLDATACOPY; CODECOPY; EXTCODECOPY; RETURNDATACOPY; DLOADBYTES; SHA3; LOG]`
  >- (drule_all layout_canonical_memory_success_headroom_static >> simp[]) >>
  Cases_on `MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]`
  >- (drule_all layout_canonical_external_success_requests_headroom_static >> metis_tac[]) >>
  drule_all layout_base_opcode_cases >> disch_tac >>
  drule_all layout_canonical_ordinary_nonterm_success_headroom_static >> simp[]
QED

Theorem layout_canonical_base_nonterm_success:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs0.vs_initial_fmp) /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\ es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 /\
  layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend
    q n i s j t a /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  ~is_terminator i.inst_opcode /\ step_inst_base i s = OK post ==>
  ?tpost. step_inst_base j t = OK tpost /\
    layout_canonical_success D lo vs0 C C' q0 es qs ass qend n F a post tpost
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL layout_canonical_base_nonterm_success_headroom_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  mp_tac (Q.INST [`n` |-> `ncut`, `q` |-> `qend`] layout_cut_safe_implies_of) >>
  mp_tac (Q.INST [`l` |-> `C.ctx_functions`] (MATCH_MP listTheory.EVERY_MONOTONIC (Q.GEN `fn` fn_ptr_ok_concretize_ptr_ok))) >>
  tautLib.TAUT_TAC
QED

Theorem layout_canonical_base_jump_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C qend /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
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
    q n i s j t a /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  is_terminator i.inst_opcode /\ step_inst_base i s = OK post ==>
  ?g tpost. a = INL g /\ step_inst_base j t = OK tpost /\
    layout_completed_jump D lo vs0 C C' q0 es qs qend g i j s t post tpost /\
    control_agree post tpost
Proof
  strip_tac >> Cases_on `a`
  >- (drule_all layout_canonical_jump_success_headroom_static >> metis_tac[]) >>
  drule_all layout_canonical_corridor_success_headroom_static >> simp[]
QED

Theorem layout_canonical_base_jump:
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
    q n i s j t a /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  is_terminator i.inst_opcode /\ step_inst_base i s = OK post ==>
  ?g tpost. a = INL g /\ step_inst_base j t = OK tpost /\
    layout_completed_jump D lo vs0 C C' q0 es qs qend g i j s t post tpost /\
    control_agree post tpost
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL layout_canonical_base_jump_headroom_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  mp_tac (Q.INST [`n` |-> `ncut`, `q` |-> `qend`] layout_cut_safe_implies_of) >>
  mp_tac (Q.INST [`l` |-> `C.ctx_functions`] (MATCH_MP listTheory.EVERY_MONOTONIC (Q.GEN `fn` fn_ptr_ok_concretize_ptr_ok))) >>
  tautLib.TAUT_TAC
QED

Theorem layout_canonical_base_exit_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C qend /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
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
    q n i s j t a /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  step_inst_base i s = r /\ (!p. r <> OK p) /\ (!e. r <> Error e) ==>
  ?r'. step_inst_base j t = r' /\
    layout_canonical_result D lo vs0 C C' q0 es qs ass qend q n r r'
Proof
  strip_tac >> Cases_on `a`
  >- (Cases_on `is_terminator i.inst_opcode`
      >- (drule_all layout_canonical_terminal_exit_headroom_static >> simp[]) >>
      drule_all layout_canonical_abort_exit_headroom_static >> simp[]) >>
  drule_all layout_canonical_corridor_exit_headroom_static >> simp[]
QED

Theorem layout_canonical_base_exit:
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
    q n i s j t a /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  step_inst_base i s = r /\ (!p. r <> OK p) /\ (!e. r <> Error e) ==>
  ?r'. step_inst_base j t = r' /\
    layout_canonical_result D lo vs0 C C' q0 es qs ass qend q n r r'
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL layout_canonical_base_exit_headroom_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  mp_tac (Q.INST [`n` |-> `ncut`, `q` |-> `qend`] layout_cut_safe_implies_of) >>
  mp_tac (Q.INST [`l` |-> `C.ctx_functions`] (MATCH_MP listTheory.EVERY_MONOTONIC (Q.GEN `fn` fn_ptr_ok_concretize_ptr_ok))) >>
  tautLib.TAUT_TAC
QED

(* The certificate's es and qs are the path's projections. *)
val on_path = REWRITE_RULE [] o
  Q.INST [`es` |-> `MAP FST path`, `qs` |-> `MAP SND path`];

Theorem layout_canonical_base_certificate_fuel_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C qend /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs0.vs_initial_fmp) /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\ es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 ==>
  selected_base_certificate_fuel C C' q0 path
    (layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend)
    (events_OS C C' (layout_deferred_OS D lo vs0 C C' q0 path es qs ass qend))
Proof
  strip_tac >>
  qpat_x_assum `es = _` SUBST_ALL_TAC >> qpat_x_assum `qs = _` SUBST_ALL_TAC >>
  rewrite_tac[selected_base_certificate_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `layout_canonical_ES _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [layout_canonical_ES_def]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  reverse (Cases_on `?a. layout_canonical_step_witness D lo vs0 C C' q0
    (MAP FST path) (MAP SND path) ass qend q n i s j t a`)
  >- (qpat_x_assum `(?a. layout_canonical_step_witness _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) \/ _`
        mp_tac >>
      simp[] >> strip_tac >>
      simp[selected_step_match_fuel_def, events_OS_def, layout_deferred_noninvoke] >>
      mp_tac (Q.INST [`fn` |-> `fn'`, `k` |-> `k`, `C'` |-> `C'`, `D` |-> `D`, `lo` |-> `lo`,
       `vs0` |-> `vs0`, `q0` |-> `q0`,
       `es` |-> `MAP FST (path:(origin_event option # joint_config) list)`,
       `qs` |-> `MAP SND (path:(origin_event option # joint_config) list)`,
       `ass` |-> `ass`, `qend` |-> `qend`,
       `q` |-> `q`, `n` |-> `n`] layout_decode_virtual_inst_match) >>
      gvs[]) >>
  qpat_x_assum `?a. layout_canonical_step_witness _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    strip_assume_tac >>
  `j.inst_opcode <> INVOKE` by metis_tac[layout_canonical_step_witness_not_invoke] >>
  `!r r'. step_events_agree C C' i s j t r r'` by
    (rpt gen_tac >> irule step_events_agree_plain >>
     metis_tac[layout_canonical_step_witness_gas]) >>
  simp[selected_step_match_fuel_noninvoke, selected_step_match_def,
       events_OS_def, layout_deferred_noninvoke] >>
  Cases_on `?p. r = OK p`
  >- (qpat_x_assum `?p. _` strip_assume_tac >>
      qpat_x_assum `r = _` SUBST_ALL_TAC >> rename1 `OK post` >>
      Cases_on `is_terminator i.inst_opcode`
      >- (drule_all (on_path layout_canonical_base_jump_headroom_static) >> strip_tac >>
          qexists `OK tpost` >> conj_tac >- (irule finite_step_base >> simp[]) >>
          qpat_x_assum `layout_canonical_step_witness _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
          simp[layout_canonical_OS_def] >> rpt strip_tac >>
          drule_all (on_path layout_canonical_base_jump_headroom_static) >> strip_tac >> gvs[]) >>
      drule_all (on_path layout_canonical_base_nonterm_success_headroom_static) >> strip_tac >>
      qexists `OK tpost` >> conj_tac >- (irule finite_step_base >> simp[]) >>
      qpat_x_assum `layout_canonical_step_witness _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
      simp[layout_canonical_OS_def] >> rpt strip_tac >>
      drule_all (on_path layout_canonical_base_nonterm_success_headroom_static) >> strip_tac >> gvs[]) >>
  `!p. r <> OK p` by metis_tac[] >>
  drule_all (on_path layout_canonical_base_exit_headroom_static) >> strip_tac >>
  qexists `r'` >> conj_tac
  >- (irule finite_step_base >> simp[] >> metis_tac[layout_canonical_result_not_error]) >>
  simp[layout_canonical_OS_def] >> Cases_on `r` >> fs[]
QED

Theorem layout_canonical_base_certificate_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs0.vs_initial_fmp) /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\ es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 ==>
  selected_base_certificate_fuel C C' q0 path
    (layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend)
    (events_OS C C' (layout_deferred_OS D lo vs0 C C' q0 path es qs ass qend))
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL layout_canonical_base_certificate_fuel_headroom_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  mp_tac (Q.INST [`n` |-> `ncut`, `q` |-> `qend`] layout_cut_safe_implies_of) >>
  mp_tac (Q.INST [`l` |-> `C.ctx_functions`] (MATCH_MP listTheory.EVERY_MONOTONIC (Q.GEN `fn` fn_ptr_ok_concretize_ptr_ok))) >>
  tautLib.TAUT_TAC
QED
