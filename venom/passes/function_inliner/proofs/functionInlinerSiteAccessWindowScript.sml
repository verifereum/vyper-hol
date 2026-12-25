Theory functionInlinerSiteAccessWindow
Ancestors
  ptrForwardRevertTaintProps[qualified,ignore_grammar]
  ptrSafeRun[qualified] decodeStopReach[qualified]
  o2FunctionInlinerContract o2PassContract
  functionInlinerSiteReachSync contextActiveInstProps contextRawReachable
  functionInlinerSiteReach functionInlinerSiteGuard functionInlinerSiteInv
  functionInlinerSiteShape
  functionInlinerContract functionInlinerSiteAccessShape
  simplifyCfgFramePrefixes lowerDloadPtrForward
  concretizePtrForwardingTaintHistory concretizePtrChronologicalHistory
  contextCodegenRel ptrDiscipline venomInst venomWf venomState
  fcgDefs fcgPruning fcgCorrectnessProof ctxLookupAgree ctxLookupAgreeHelpers fmpLowerProps
  frameAllocationOwnership allocaFrontierBound fnBlockBodySteps
  venomExecProofs venomExecSemantics venomCompilerTypes o1PassContract
  fmpStepStructural list rich_list pred_set arithmetic relation

Theorem inl_revert_forward_unique_start[local]:
  revert_forward_pair bb i j /\ revert_forward_pair bb k j ==> i = k
Proof
  strip_tac >>
  `i < j /\ k < j /\
   (?a. get_instruction bb i = SOME a /\ a.inst_opcode = RETURNDATACOPY) /\
   (?b. get_instruction bb k = SOME b /\ b.inst_opcode = RETURNDATACOPY)` by
    metis_tac[revert_forward_pair_def] >>
  Cases_on `i = k` >> simp[] >>
  `i < k \/ k < i` by decide_tac
  >- (fs[revert_forward_pair_def] >>
      qpat_assum `!m a. i < m /\ _ ==> _` (qspecl_then [`k`,`b`] mp_tac) >> simp[]) >>
  fs[revert_forward_pair_def] >>
  qpat_assum `!m b. k < m /\ _ ==> _` (qspecl_then [`i`,`a`] mp_tac) >> simp[]
QED

Theorem inl_cut_safe_window_cases:
  wf_function fn /\ active_inst fn inst s /\ inliner_cut_safe_window fn s ==>
  inst.inst_opcode = ASSIGN \/
  (inst.inst_opcode = REVERT /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s)
Proof
  simp[inliner_cut_safe_window_def] >> rpt strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by metis_tac[scfg_active_lookup] >>
  `i <= s.vs_inst_idx` by decide_tac >>
  drule_all revert_forward_pair_interval_opcode >> strip_tac >> fs[] >>
  conj_tac >- (simp[in_revert_forward_def, revert_forward_at_def] >> metis_tac[]) >>
  simp[rfp_cut_safe_at_def] >> rpt strip_tac >> gvs[]
  >- (qpat_x_assum `revert_forward_pair bb s.vs_inst_idx _` mp_tac >>
      simp[revert_forward_pair_def] >> metis_tac[]) >>
  `i' = i` by metis_tac[inl_revert_forward_unique_start] >> simp[]
QED

Theorem inl_cut_safe_window_checked_read:
  wf_function fn /\ active_inst fn inst s /\ ~inliner_cut_safe_window fn s /\
  MEM (off,len) (source_memory_read_ranges inst s) ==>
  ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s
Proof
  CCONTR_TAC >> gvs[in_revert_forward_def, revert_forward_at_def]
  >- (`get_instruction bb s.vs_inst_idx = SOME inst` by metis_tac[scfg_active_lookup] >>
      `inst.inst_opcode = RETURNDATACOPY` by
        (qpat_x_assum `revert_forward_pair _ _ _` mp_tac >>
         simp[revert_forward_pair_def] >> metis_tac[]) >>
      fs[source_memory_read_ranges_def]) >>
  `j < s.vs_inst_idx` by fs[revert_forward_pair_def] >>
  fs[rfp_cut_safe_at_def, inliner_cut_safe_window_def] >> metis_tac[LESS_EQ_REFL]
QED

Theorem inl_reachable_lookup[local]:
  fcg_is_reachable (fcg_analyze C) nm ==>
  lookup_function nm (reachable_ctx C).ctx_functions = lookup_function nm C.ctx_functions
Proof
  qspec_then `<|cu_context := C; cu_data_segment := []|>` mp_tac
    (GEN_ALL lookup_function_prune_fcg_reachable)
  >> simp[prune_unit_fcg_unreachable_def, reachable_ctx_def]
QED

(* Forget the allocation guard only in the step witness, not in the members
   of its history. Pruning keeps just the functions with well-formed code. *)
Definition inl_guarded_observe_def:
  inl_guarded_observe vs C a <=>
    inliner_checked_reachable vs C a.po_stack a.po_params a.po_prov a.po_taint
      a.po_fn a.po_inst a.po_state /\ inliner_headroom_at C a.po_state
End

Definition inl_guarded_chrono_def:
  inl_guarded_chrono vs C a <=>
    ?h. ptr_chrono_history vs (reachable_ctx C) h a /\
        EVERY (inl_guarded_observe vs C) h
End

(* The chronology runs in the pruned context for instruction well-formedness.
   Each observation retains its guarded prefix in the original context. *)
Overload inl_while_observe[local] =
  ``\Q vs C a. frame_reachable_while F Q vs C a.po_stack a.po_params a.po_prov
    a.po_taint a.po_fn a.po_inst a.po_state``

Overload inl_while_gate[local] =
  ``\Q a. Q a.po_prov a.po_taint a.po_fn a.po_inst a.po_state``

Overload inl_while_chrono[local] =
  ``\Q vs C a. ?h. ptr_chrono_history vs (reachable_ctx C) h a /\
    EVERY (inl_while_observe Q vs C) h /\ EVERY (inl_while_gate Q) (FRONT h)``

Triviality inl_while_chrono_extend:
  inl_while_chrono Q vs C a /\ ptr_chrono_step (reachable_ctx C) a b /\
  inl_while_gate Q a /\ inl_while_observe Q vs C b ==> inl_while_chrono Q vs C b
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2 (qx_choose_then `h` strip_assume_tac)
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_then strip_assume_tac ptr_chrono_history_end >>
  qexists_tac `h ++ [b]` >> simp[EVERY_APPEND, FRONT_APPEND] >>
  conj_tac >- metis_tac[ptr_chrono_history_snoc] >>
  qpat_assum `h <> []` (fn th =>
    ONCE_REWRITE_TAC [GSYM (MATCH_MP APPEND_FRONT_LAST th)]) >>
  simp[EVERY_APPEND]
QED

Triviality inl_while_chrono_fn:
  ptr_chrono_history vs (reachable_ctx C) h (ptr_observe stk PG G tn fn inst s) ==>
  MEM fn (reachable_ctx C).ctx_functions
Proof
  BETA_TAC >> strip_tac >> drule ptr_chrono_history_reachable >>
  simp[ptr_observation_reachable_def, ptr_observe_def] >>
  metis_tac[ptrSafeRunTheory.frame_reachable_functions_member]
QED

Triviality inl_while_chrono_history:
  !Q vs C stk PG G tn fn inst s.
    frame_reachable_while F Q vs C stk PG G tn fn inst s ==> ctx_wf C ==>
    inl_while_chrono Q vs C (ptr_observe stk PG G tn fn inst s)
Proof
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [mode_step_taint_def, callee_entry_taint_false]
    (Q.SPEC `F` frame_reachable_while_strongind)) >> rpt conj_tac
  >- (rpt strip_tac >> gvs[] >> BETA_TAC >>
      qexists_tac `[ptr_observe [] [] FEMPTY entry_taint fn inst s]` >> simp[] >>
      conj_tac >- (irule ptr_chrono_history_entry >>
        `lookup_function name (reachable_ctx C).ctx_functions = SOME fn` by
          metis_tac[inl_reachable_lookup, fcg_analyze_entry_reachable] >>
        fs[reachable_ctx_def] >> metis_tac[]) >>
      simp[ptr_observe_def] >>
      metis_tac[frame_reachable_while_entry])
  >- (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      strip_tac >> res_tac >>
      match_mp_tac (Q.INST [`a` |-> `ptr_observe stk PG G tn fn inst s`]
        inl_while_chrono_extend) >>
      conj_tac >- (BETA_TAC >> qexists_tac `h` >> simp[]) >>
      conj_tac >- metis_tac[ptr_chrono_step_next, step_inst_non_invoke] >>
      simp[ptr_observe_def] >> metis_tac[SRULE [mode_step_taint_def] (Q.SPEC `F` frame_reachable_while_next)])
  >- (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      strip_tac >> res_tac >>
      `inst.inst_opcode <> INVOKE` by
        (drule_all step_inst_ok_terminator_jump >> rpt strip_tac >> gvs[]) >>
      match_mp_tac (Q.INST [`a` |-> `ptr_observe stk PG G tn fn inst s`]
        inl_while_chrono_extend) >>
      conj_tac >- (BETA_TAC >> qexists_tac `h` >> simp[]) >>
      conj_tac >- metis_tac[ptr_chrono_step_block, step_inst_non_invoke] >>
      simp[ptr_observe_def] >> metis_tac[frame_reachable_while_block])
  >- (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      strip_tac >> res_tac >>
      qmatch_asmsub_rename_tac `decode_invoke calli = SOME (nm,ops)` >>
      qmatch_asmsub_rename_tac `lookup_function nm C.ctx_functions = SOME callee` >>
      drule inl_while_chrono_fn >> strip_tac >>
      `calli.inst_operands = Label nm :: ops` by
        (qpat_x_assum `decode_invoke calli = SOME (nm,ops)` mp_tac >>
         rw[decode_invoke_def, AllCaseEqs()] >> gvs[]) >>
      `MEM nm (ctx_fn_names C)` by
        (simp[ctx_fn_names_def] >> metis_tac[venomInstTheory.lookup_function_mem]) >>
      `fcg_is_reachable (fcg_analyze C) nm` by
        metis_tac[reachable_ctx_call_target, active_inst_mem_fn_insts] >>
      `lookup_function nm (reachable_ctx C).ctx_functions = SOME callee` by
        metis_tac[inl_reachable_lookup] >>
      match_mp_tac (Q.INST [`a` |-> `ptr_observe stk PG G tn fn calli s`]
        inl_while_chrono_extend) >>
      conj_tac >- (BETA_TAC >> qexists_tac `h` >> simp[]) >>
      conj_tac >- metis_tac[ptr_chrono_step_call] >>
      simp[ptr_observe_def] >> metis_tac[SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  strip_tac >> res_tac >>
  match_mp_tac (Q.INST [`a` |-> `ptr_observe (f::stk) PG G tn fn inst s`]
    inl_while_chrono_extend) >>
  conj_tac >- (BETA_TAC >> qexists_tac `h` >> simp[]) >>
  conj_tac >- metis_tac[ptr_chrono_step_ret, step_inst_invoke_not_intret, step_inst_non_invoke] >>
  simp[ptr_observe_def] >> metis_tac[SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_ret)]
QED

Theorem inl_guarded_chrono[local]:
  !Q vs C stk PG G tn fn inst s.
    frame_reachable_while F Q vs C stk PG G tn fn inst s ==>
    Q = (\G tn fn inst s. inliner_allocation_fits vs C inst s /\
                          inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s) /\
    vs.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
    ctx_wf C /\ inliner_headroom_at C s ==>
    inl_guarded_chrono vs C (ptr_observe stk PG G tn fn inst s)
Proof
  rpt gen_tac >> disch_then assume_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> gvs[] >>
  drule_all inl_while_chrono_history >> BETA_TAC >>
  disch_then (qx_choose_then `h` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_then strip_assume_tac ptr_chrono_history_end >>
  simp[inl_guarded_chrono_def] >> qexists_tac `h` >> simp[] >>
  simp[EVERY_MEM, inl_guarded_observe_def, inliner_checked_reachable_def] >>
  rpt strip_tac
  >- fs[EVERY_MEM] >>
  qpat_assum `h <> []` (fn th =>
    qpat_x_assum `MEM a h`
      (mp_tac o PURE_ONCE_REWRITE_RULE [GSYM (MATCH_MP APPEND_FRONT_LAST th)])) >>
  simp[MEM_APPEND] >> strip_tac >> gvs[ptr_observe_def, EVERY_MEM]
QED

Theorem inl_chrono_revert_taint[local]:
  ptr_chrono_history vs C h a /\
  EVERY wf_function C.ctx_functions /\
  EVERY (\fn. EVERY inst_wf (fn_insts fn)) C.ctx_functions /\
  (!b op. MEM b h /\ b.po_inst.inst_opcode = RETURNDATACOPY /\
          MEM op b.po_inst.inst_operands ==> op_taint b.po_taint op = {}) /\
  lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i a.po_state.vs_inst_idx ==>
  taint_ok a.po_fn a.po_taint a.po_inst a.po_state
Proof
  strip_tac >>
  `!op. MEM op a.po_inst.inst_operands ==> op_taint a.po_taint op = {}` by
    metis_tac[ptr_chrono_forward_revert_operands_clean] >>
  `DISJOINT (range_bytes (source_memory_read_ranges a.po_inst a.po_state)) a.po_taint.t_mem` by
    metis_tac[ptrForwardRevertTaintPropsTheory.ptr_chrono_forward_revert_range_clean] >>
  fs[taint_ok_def, DISJOINT_ALT, range_bytes_def] >> metis_tac[]
QED

Theorem inl_window_taint_while_at:
  frame_reachable_while F Q vs C stk PG G tn fn inst s /\
  inliner_shape_ok_at shape C /\ inliner_cut_safe_window fn s /\
  (!stk' PG' G' tn' fn' inst' s'.
     frame_reachable_while F Q vs C stk' PG' G' tn' fn' inst' s' /\
     Q G' tn' fn' inst' s' /\ ~inliner_cut_safe_window fn' s' /\
     inst'.inst_opcode = RETURNDATACOPY ==>
     !op. MEM op inst'.inst_operands ==> op_taint tn' op = {}) ==>
  taint_ok fn tn inst s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY wf_function C.ctx_functions /\ ctx_wf C` by
    (Cases_on `shape`
     >- metis_tac[inliner_shape_ok_at_o1, inliner_shape_context_functions, inliner_shape_ctx_wf] >>
     fs[inliner_shape_ok_at_def, o1_ctx_shape_at_def, ctx_wf_def,
        ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def,
        reachable_ctx_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> metis_tac[]) >>
  `EVERY wf_function (reachable_ctx C).ctx_functions /\
   EVERY (\fn. EVERY inst_wf (fn_insts fn)) (reachable_ctx C).ctx_functions` by
    (Cases_on `shape` >>
     fs[inliner_shape_ok_at_def, inliner_shape_ok_def, o1_ctx_shape_at_def,
        o1_ctx_shape_def, o1_fn_shape_at_def, o1_fn_shape_def,
        fn_inst_wf_fn_insts, EVERY_MEM] >>
     metis_tac[]) >>
  drule_all inl_while_chrono_history >> BETA_TAC >>
  disch_then (qx_choose_then `h` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  `raw_reachable vs C fn inst s` by
    metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
  drule_then assume_tac raw_reachable_active >>
  drule_then strip_assume_tac raw_reachable_members >>
  `wf_function fn` by fs[EVERY_MEM] >>
  qpat_x_assum `inliner_cut_safe_window fn s` mp_tac >>
  simp[inliner_cut_safe_window_def] >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by metis_tac[scfg_active_lookup] >>
  `i <= s.vs_inst_idx` by decide_tac >>
  drule_all revert_forward_pair_interval_opcode >> strip_tac >> gvs[]
  >- simp[taint_ok_def, source_memory_read_ranges_def] >>
  `!b op. MEM b h /\ b.po_inst.inst_opcode = RETURNDATACOPY /\
          MEM op b.po_inst.inst_operands ==> op_taint b.po_taint op = {}` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     `frame_reachable_while F Q vs C b.po_stack b.po_params b.po_prov b.po_taint
         b.po_fn b.po_inst b.po_state` by fs[EVERY_MEM] >>
     `MEM b (FRONT h)` by
       (drule_then strip_assume_tac ptr_chrono_history_end >>
        qpat_assum `h <> []` (fn th =>
          qpat_x_assum `MEM b h`
            (mp_tac o PURE_ONCE_REWRITE_RULE [GSYM (MATCH_MP APPEND_FRONT_LAST th)])) >>
        simp[MEM_APPEND] >> strip_tac >> gvs[ptr_observe_def]) >>
     `Q b.po_prov b.po_taint b.po_fn b.po_inst b.po_state` by fs[EVERY_MEM] >>
     drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
     `raw_reachable vs C b.po_fn b.po_inst b.po_state` by
       metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
     drule_then assume_tac raw_reachable_active >>
     drule_then strip_assume_tac raw_reachable_members >>
     `wf_function b.po_fn` by fs[EVERY_MEM] >>
     `~inliner_cut_safe_window b.po_fn b.po_state` by
       (strip_tac >> drule_all inl_cut_safe_window_cases >> rpt strip_tac >> gvs[]) >>
     metis_tac[]) >>
  drule inl_chrono_revert_taint >> simp[ptr_observe_def] >> metis_tac[]
QED

Theorem inl_window_taint_while:
  frame_reachable_while F Q vs C stk PG G tn fn inst s /\
  inliner_shape_ok C /\ inliner_cut_safe_window fn s /\
  (!stk' PG' G' tn' fn' inst' s'.
     frame_reachable_while F Q vs C stk' PG' G' tn' fn' inst' s' /\
     Q G' tn' fn' inst' s' /\ ~inliner_cut_safe_window fn' s' /\
     inst'.inst_opcode = RETURNDATACOPY ==>
     !op. MEM op inst'.inst_operands ==> op_taint tn' op = {}) ==>
  taint_ok fn tn inst s
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_window_taint_while_at))
QED

Theorem inl_guarded_window_taint:
  inliner_checked_reachable vs C stk PG G tn fn inst s /\
  inliner_headroom_at C s /\ inliner_shape_ok C /\ inliner_cut_safe_window fn s /\
  (!stk' PG' G' tn' fn' inst' s'.
     inliner_checked_reachable vs C stk' PG' G' tn' fn' inst' s' /\
     inliner_headroom_at C s' /\
     ~inliner_cut_safe_window fn' s' /\ inst'.inst_opcode = RETURNDATACOPY ==>
     !op. MEM op inst'.inst_operands ==> op_taint tn' op = {}) ==>
  taint_ok fn tn inst s
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions /\ o1_ctx_shape (reachable_ctx C) /\ ctx_wf C` by
    (imp_res_tac inliner_shape_ctx_wf >> fs[inliner_shape_ok_def]) >>
  `EVERY wf_function (reachable_ctx C).ctx_functions /\
   EVERY (\fn. EVERY inst_wf (fn_insts fn)) (reachable_ctx C).ctx_functions` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, fn_inst_wf_fn_insts, EVERY_MEM] >>
     metis_tac[]) >>
  drule_then assume_tac inliner_checked_reachable_guarded >>
  qpat_assum `inliner_checked_reachable _ _ _ _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE[inliner_checked_reachable_def]) >>
  drule (Q.SPECL [`\G tn fn inst s. inliner_allocation_fits vs C inst s /\
                     inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s`,
                  `vs`, `C`] inl_guarded_chrono) >>
  simp[inl_guarded_chrono_def] >> strip_tac >>
  drule guarded_frame_reachable_members >> strip_tac >>
  `wf_function fn` by fs[EVERY_MEM] >>
  qpat_x_assum `inliner_cut_safe_window fn s` mp_tac >>
  simp[inliner_cut_safe_window_def] >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by metis_tac[scfg_active_lookup] >>
  `i <= s.vs_inst_idx` by decide_tac >>
  drule_all revert_forward_pair_interval_opcode >> strip_tac >> gvs[]
  >- simp[taint_ok_def, source_memory_read_ranges_def] >>
  `!b op. MEM b h /\ b.po_inst.inst_opcode = RETURNDATACOPY /\
          MEM op b.po_inst.inst_operands ==> op_taint b.po_taint op = {}` by
    (rpt strip_tac >>
     `inl_guarded_observe vs C b` by fs[EVERY_MEM] >>
     fs[inl_guarded_observe_def] >>
     drule inliner_checked_reachable_guarded >> strip_tac >>
     drule guarded_frame_reachable_members >> strip_tac >>
     `wf_function b.po_fn` by fs[EVERY_MEM] >>
     `~inliner_cut_safe_window b.po_fn b.po_state` by
       (strip_tac >> drule_all inl_cut_safe_window_cases >> rpt strip_tac >> gvs[]) >>
     metis_tac[]) >>
  drule inl_chrono_revert_taint >> simp[ptr_observe_def] >> metis_tac[]
QED
