Theory decodeJointNonforward
Ancestors
  decodeAbortDefs venomEffects frameJointRevert frameJointTrace lowerDloadPtrForward
  contextCodegenRel contextRawReachable frameJointTransition
  frameRawProjection frameOriginReachable frameOriginHistory
  concretizePtrCoverageStaticMemReachability venomWf venomInst
  list rich_list arithmetic

(* A forwarding interval is an instruction-list barrier, independently
   of how the evaluator arrived at the interval. *)
Theorem decode_abort_run_forwarding_interval[local]:
  revert_forward_pair bb i r /\ i <= k /\ k <= r ==>
  ~decode_abort_run (DROP k bb.bb_instructions) s
Proof
  `!d bb i r k s.
     d = r - k /\ revert_forward_pair bb i r /\ i <= k /\ k <= r ==>
     ~decode_abort_run (DROP k bb.bb_instructions) s`
    suffices_by (strip_tac >> metis_tac[]) >>
  completeInduct_on `d` >> rpt strip_tac >>
  `r < LENGTH bb.bb_instructions` by
    (fs[revert_forward_pair_def, get_instruction_def, AllCaseEqs()]) >>
  `k < LENGTH bb.bb_instructions` by decide_tac >>
  `get_instruction bb k = SOME (EL k bb.bb_instructions)` by
    simp[get_instruction_def] >>
  `DROP k bb.bb_instructions =
     EL k bb.bb_instructions :: DROP (SUC k) bb.bb_instructions` by
    simp[Once DROP_CONS_EL] >>
  drule_all revert_forward_pair_interval_opcode >> strip_tac >>
  gvs[decode_abort_run_def, decode_fault_at_def,
      decode_prefix_opcode_def, operand_only_opcode_def, is_terminator_def, write_effects_def] >>
  `r - SUC k < r - k /\ i <= SUC k /\ SUC k <= r` by decide_tac >>
  qpat_x_assum `!m. _` (qspec_then `r - SUC k` mp_tac) >>
  simp[] >> map_every qexists_tac [`bb`, `i`, `r`, `SUC k`] >> simp[] >>
  goal_assum drule >> simp[]
QED

Theorem decode_abort_prefix_not_forwarding:
  in_decode_abort_prefix fn s ==> ~in_revert_forward fn s
Proof
  rw[in_decode_abort_prefix_def, in_revert_forward_def, revert_forward_at_def] >>
  gvs[] >> strip_tac >>
  qpat_assum `revert_forward_pair _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE[revert_forward_pair_def]) >>
  metis_tac[decode_abort_run_forwarding_interval, LESS_EQ_REFL, LESS_IMP_LESS_OR_EQ]
QED

Theorem decode_joint_trace_nonforward:
  joint_trace vs0 C q0 evs qs
    (JointConfig stk PG G tn f i t oms om hs h) /\
  in_decode_abort_prefix f t /\
  k <= LENGTH evs /\
  EL k (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn inst s oms0 om0 hs0 h0 /\
  ALL_DISTINCT (fn_labels fn) ==>
  ~in_revert_forward fn s
Proof
  strip_tac >> strip_tac >>
  qpat_x_assum `in_revert_forward _ _`
    (strip_assume_tac o REWRITE_RULE[in_revert_forward_def, revert_forward_at_def]) >>
  `?start stop. joint_revert_suffix fn bb start stop (EL k (q0::qs))` by
    (simp[joint_revert_suffix_def] >>
     qpat_assum `revert_forward_pair _ _ _`
       (assume_tac o CONJUNCT1 o REWRITE_RULE[revert_forward_pair_def]) >>
     metis_tac[LESS_EQ_REFL, LESS_IMP_LESS_OR_EQ]) >>
  `joint_revert_suffix fn bb start stop (EL (LENGTH evs) (q0::qs))` by
    (irule joint_trace_revert_suffix >> simp[] >> conj_tac
     >- (qexists_tac `k` >> simp[]) >>
     goal_assum (drule_at (Pat `joint_trace _ _ _ _ _ _`)) >> simp[]) >>
  drule joint_trace_endpoint >> strip_tac >>
  gvs[joint_revert_suffix_def, in_decode_abort_prefix_def] >>
  drule_all decode_abort_run_forwarding_interval >>
  simp[] >> goal_assum drule >> simp[]
QED

Theorem decode_first_overlap_trace:
  EVERY wf_function C.ctx_functions /\
  codegen_memory_obligations Inv C cpl /\
  codegen_reachability_package Inv C vs /\
  raw_reachable vs C f i t /\ i.inst_opcode = MLOAD /\
  in_decode_abort_prefix f t /\ ~source_memory_reads_disjoint cpl i t ==>
  ?q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
    joint_trace vs C q0 evs qs qlast /\ j <= LENGTH evs /\
    EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
    inst.inst_opcode = MLOAD /\ in_decode_abort_prefix fn s /\
    ~source_memory_reads_disjoint cpl inst s /\ raw_reachable vs C fn inst s /\
    (!k stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
      k < j /\ EL k (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 ==>
      raw_reachable vs C fn0 inst0 s0 /\ ~in_revert_forward fn0 s0 /\
      source_memory_reads_disjoint cpl inst0 s0 /\
      context_source_memory_writes_disjoint cpl inst0 s0)
Proof
  strip_tac >> drule ptr_raw_reachable_frame >> strip_tac >>
  drule frame_reachable_has_origins >> strip_tac >>
  drule origin_frame_has_joint_history >> strip_tac >>
  drule joint_history_trace >>
  disch_then (qx_choosel_then [`q0`, `evs`, `qs`] assume_tac) >>
  qabbrev_tac `qlast = JointConfig stk PG G tn f i t oms om hs h` >>
  `EL (LENGTH evs) (q0::qs) = qlast` by metis_tac[joint_trace_endpoint] >>
  qabbrev_tac `crossing = \k: num.
      k <= LENGTH evs /\
      case EL k (q0::qs) of JointConfig _ _ _ _ fn inst s _ _ _ _ =>
        inst.inst_opcode = MLOAD /\ ~source_memory_reads_disjoint cpl inst s` >>
  mp_tac (Q.SPEC `crossing:num -> bool` arithmeticTheory.WOP) >>
  impl_tac >- (qexists_tac `LENGTH evs` >> simp[Abbr `crossing`, Abbr `qlast`]) >>
  disch_then (qx_choose_then `j` strip_assume_tac) >>
  Cases_on `EL j (q0::qs)` >> rfs[Abbr `crossing`] >>
  rename1 `EL j (q0::qs) = JointConfig jstk jPG jG jtn jf ji jt joms jom jhs jh` >>
  `ji.inst_opcode = MLOAD /\ ~source_memory_reads_disjoint cpl ji jt` by
    (qpat_x_assum `EL j (q0::qs) = _` SUBST_ALL_TAC >>
     fs[joint_config_case_def]) >>
  `!k stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
    k <= LENGTH evs /\ EL k (q0::qs) =
      JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 ==>
    raw_reachable vs C fn0 inst0 s0 /\ ~in_revert_forward fn0 s0 /\ Inv C fn0 inst0 s0` by
    (rpt gen_tac >> strip_tac >>
     `joint_config_reachable vs C (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0)` by
       metis_tac[joint_trace_reachable_at] >>
     `raw_reachable vs C fn0 inst0 s0` by metis_tac[joint_config_raw] >>
     `MEM fn0 C.ctx_functions` by metis_tac[raw_reachable_members] >>
     `ALL_DISTINCT (fn_labels fn0)` by fs[EVERY_MEM, wf_function_def] >>
     `~in_revert_forward fn0 s0` by
       (unabbrev_all_tac >> drule_all decode_joint_trace_nonforward >> simp[]) >>
     metis_tac[raw_reachable_least]) >>
  `raw_reachable vs C jf ji jt /\ ~in_revert_forward jf jt /\ Inv C jf ji jt` by
    metis_tac[] >>
  `MEM jf C.ctx_functions /\ MEM ji (fn_insts jf)` by metis_tac[raw_reachable_members] >>
  `in_decode_abort_prefix jf jt` by
    (qpat_assum `codegen_memory_obligations _ _ _`
       (mp_tac o Q.SPECL [`jf`, `ji`, `jt`, `jt`, `0`] o
        REWRITE_RULE[codegen_memory_obligations_def]) >> simp[]) >>
  qexistsl_tac [`q0`, `evs`, `qs`, `qlast`, `j`, `jstk`, `jPG`, `jG`, `jtn`,
    `jf`, `ji`, `jt`, `joms`, `jom`, `jhs`, `jh`] >> simp[] >>
  rpt gen_tac >> strip_tac >>
  rename1 `EL k (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0` >>
  `k <= LENGTH evs` by decide_tac >>
  `raw_reachable vs C fn0 inst0 s0 /\ ~in_revert_forward fn0 s0 /\ Inv C fn0 inst0 s0` by
    metis_tac[] >>
  simp[] >>
  `MEM fn0 C.ctx_functions /\ MEM inst0 (fn_insts fn0)` by metis_tac[raw_reachable_members] >>
  `inst0.inst_opcode = MLOAD ==> source_memory_reads_disjoint cpl inst0 s0` by
    (qpat_assum `EL k (q0::qs) = _` (fn eq =>
       qpat_assum `!k. k < j ==> ~_` (mp_tac o REWRITE_RULE[eq, joint_config_case_def] o Q.SPEC `k`)) >> simp[]) >>
  qpat_assum `codegen_memory_obligations _ _ _`
    (mp_tac o Q.SPECL [`fn0`, `inst0`, `s0`, `s0`, `0`] o
     REWRITE_RULE[codegen_memory_obligations_def]) >>
  simp[] >> metis_tac[]
QED
