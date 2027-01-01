Theory concretizeLayoutCanonicalBaseTerminalExit
Ancestors concretizePtrRow o2ConcretizeSharedPilotScratch[qualified]
  concretizeLayoutCutSafe concretizeLayoutCanonicalBase concretizeLayoutCanonicalDriver
  concretizeLayoutSelectedBaseInterface concretizeLayoutCompletedJump
  concretizeStepStructure frameFiniteJointDecoration
  concretizeLayoutLocalTerminals concretizeLayoutPhaseOrigin
  frameRelocationLocal frameRelocationEnvironment
  concretizeLayoutPhaseHalt concretizeLayoutPhaseReturn
  concretizeLayoutPhaseSelfdestruct concretizeLayoutLocalSelfdestruct
  ptrDiscipline venomExecSemantics venomInst list
  frameResolvedTrace frameRelocationReachableSupport frameRelocationValues
  frameRelocationCleanOperands pointerConfinedDefs memLocDefs
  concretizeLayoutAlignedControl frameJointTrace frameOriginHistory
  frameOriginReachable frameAllocationOwnership frameJointTransition o1PassContract
  contextCodegenRel

Theorem terminal_exit_cases[local]:
  is_terminator i.inst_opcode /\ i.inst_opcode <> DRET /\
  i.inst_opcode <> RETFMP /\ step_inst_base i s = r /\
  (!p. r <> OK p) /\ (!e. r <> Error e) ==>
  (?post. r = Halt post /\ MEM i.inst_opcode [STOP; SINK; RETURN; SELFDESTRUCT]) \/
  (?a post. r = Abort a post /\ MEM i.inst_opcode [INVALID; REVERT; SELFDESTRUCT]) \/
  (?ret post. r = IntRet ret post /\ i.inst_opcode = RET)
Proof
  Cases_on `i.inst_opcode` >> simp[is_terminator_def] >>
  pure_once_rewrite_tac[step_inst_base_def] >>
  asm_rewrite_tac[opcode_case_def] >>
  simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* Leaf of the exhaustive base certificate: a terminator that halts, aborts
   or returns (STOP, RETURN, SINK, REVERT, INVALID, SELFDESTRUCT, RET). *)

Theorem layout_canonical_terminal_exit_headroom_static:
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
    q n i s j t (INL g) /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  is_terminator i.inst_opcode /\
  step_inst_base i s = r /\ (!p. r <> OK p) /\ (!e. r <> Error e) ==>
  ?r'. step_inst_base j t = r' /\
    layout_canonical_result D lo vs0 C C' q0 es qs ass qend q n r r'
Proof
  strip_tac >> drule_all layout_canonical_ordinary_environment >> strip_tac >>
  `gas_cut ncut vs0 s /\ ptr_discipline_upto_of F fn_concretize_ptr_ok lo ncut C vs0` by
    (drule_all layout_ordinary_entry_cut >> simp[]) >>
  `i.inst_opcode <> ALLOCA` by
    (strip_tac >> fs[is_terminator_def]) >>
  `j = i` by gvs[concretize_positions_unchanged] >>
  gvs[is_terminator_def] >>
  `i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP` by
    (`i.inst_opcode <> SETFMP` by (strip_tac >> fs[is_terminator_def]) >>
     drule_all fn_concretize_ptr_ok_non_setfmp >> simp[]) >>
  `active_inst fn i s` by fs[decoration_at_def] >>
  mp_tac (Q.INST [`r` |-> `step_inst_base i s`] terminal_exit_cases) >>
  (impl_tac >- simp[]) >> strip_tac
  >- suspend "halt"
  >- suspend "abort"
  >> suspend "ret"
QED

Resume layout_canonical_terminal_exit_headroom_static[halt]:
  `step_inst 0 C i s = Halt post` by simp[step_inst_non_invoke] >>
  `?tpost. step_inst_base i t = Halt tpost /\
    dead_result_rel D (Halt post) (Halt tpost)` by
    (Cases_on `i.inst_opcode = RETURN`
     >- (drule_all (Q.INST [`fuel` |-> `0`, `fuel'` |-> `0`]
           layout_return_halt_static) >> simp[step_inst_non_invoke]) >>
     Cases_on `i.inst_opcode = SELFDESTRUCT`
     >- (drule_all layout_selfdestruct_halt >> simp[]) >>
     `MEM i.inst_opcode [STOP; SINK]` by fs[] >>
     drule_all (Q.INST [`fuel` |-> `0`, `fuel'` |-> `0`]
       layout_stop_sink_halt) >> simp[step_inst_non_invoke]) >>
  simp[layout_canonical_result_def]
QED

Resume layout_canonical_terminal_exit_headroom_static[abort]:
  `?tpost. step_inst_base i t = Abort a tpost /\
    dead_result_rel D (Abort a post) (Abort a tpost)` by
    (Cases_on `i.inst_opcode = INVALID`
     >- (drule_all concretize_invalid_complete >> simp[]) >>
     `layout_ordinary_state D lo C' q0 (MAP FST path) (MAP SND path) g s t` by
       fs[layout_ordinary_entry_def] >>
     `resolved_config_ok (JointConfig stk PG G tn fn i s oms om hs h)
        (birth::ids) ((rp,rv)::anns)` by
       (fs[layout_ordinary_trace_def] >> metis_tac[]) >>
     qpat_x_assum `layout_ordinary_state _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[layout_ordinary_state_def] >> strip_tac >> gvs[] >>
     Cases_on `i.inst_opcode = REVERT`
     >- (`variable_domains s t /\ s.vs_labels = t.vs_labels` by
           fs[local_rel_def, relocation_env_def] >>
         drule_all concretize_revert_complete >> simp[]) >>
     `i.inst_opcode = SELFDESTRUCT` by fs[] >>
     drule_all concretize_selfdestruct_abort_complete >> simp[]) >>
  simp[layout_canonical_result_def]
QED

Resume layout_canonical_terminal_exit_headroom_static[ret]:
  `step_inst 0 C i s = IntRet ret post` by simp[step_inst_non_invoke] >>
  drule_all (Q.INST [`fuel` |-> `0`, `fuel'` |-> `0`]
    concretizeLayoutCallResultTheory.layout_ret_endpoint_produce) >>
  strip_tac >> gvs[step_inst_non_invoke] >>
  irule layout_canonical_ret_intro >> simp[] >>
  qexists `g` >> simp[]
QED

Finalise layout_canonical_terminal_exit_headroom_static

Theorem layout_canonical_terminal_exit:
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
    q n i s j t (INL g) /\
  layout_base_lookahead C q0 path q n i s /\ decoration_at fn i s q /\
  i.inst_opcode <> INVOKE /\
  is_terminator i.inst_opcode /\
  step_inst_base i s = r /\ (!p. r <> OK p) /\ (!e. r <> Error e) ==>
  ?r'. step_inst_base j t = r' /\
    layout_canonical_result D lo vs0 C C' q0 es qs ass qend q n r r'
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL layout_canonical_terminal_exit_headroom_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  mp_tac (Q.INST [`n` |-> `ncut`, `q` |-> `qend`] layout_cut_safe_implies_of) >>
  mp_tac (Q.INST [`l` |-> `C.ctx_functions`] (MATCH_MP listTheory.EVERY_MONOTONIC (Q.GEN `fn` fn_ptr_ok_concretize_ptr_ok))) >>
  tautLib.TAUT_TAC
QED
