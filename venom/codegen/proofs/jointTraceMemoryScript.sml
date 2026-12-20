Theory jointTraceMemory
Ancestors
  contextPlanLayoutProps contextRawReachable ctxLookupAgree
  dretDesugarDefs frameJointTrace frameJointTransition frameRawProjection
  o1PassContract stackPlanGen stackPlanTypes unitMemInv
  codegenRel contextCodegenRel venomExecSemantics venomInst venomState venomWf
  arithmetic list words

Triviality normal_terminator_mem_ranges_empty:
  is_terminator inst.inst_opcode /\ inst.inst_opcode <> DRET /\
  ((?u. step_inst 0 C inst s = OK u /\ ~u.vs_halted) \/
   (?ir u. step_inst 0 C inst s = IntRet ir u)) ==>
  inst_mem_ranges inst s = []
Proof
  strip_tac >> drule_then strip_assume_tac terminator_opcode_cases >>
  gvs[inst_mem_ranges_def, source_memory_read_ranges_def,
      source_memory_write_ranges_def] >>
  gvs[step_inst_non_invoke, step_inst_base_def, AllCaseEqs()]
QED

Theorem joint_trace_lowered_mem_ok_before:
  joint_trace vs0 C q0 evs qs q /\ n <= LENGTH evs /\
  o1_ctx_shape C /\ generate_context_plan C = SOME cpl /\
  max_live_eom C = SOME eom /\ vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
  (!k. k < n ==>
    case EL k (q0::qs) of JointConfig stk PG G tn fn inst s oms om hs hist =>
      ~in_revert_forward fn s /\
      (inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode ==>
        source_memory_reads_disjoint cpl inst s /\
        context_source_memory_writes_disjoint cpl inst s) /\
      active_inst fn inst s /\
      (inst.inst_opcode = INVOKE ==>
        ?nm' ops callee args ent.
          decode_invoke inst = SOME (nm',ops) /\
          lookup_function nm' C.ctx_functions = SOME callee /\
          eval_operands ops s = SOME args /\ setup_callee callee args s = SOME ent) /\
      (inst.inst_opcode <> INVOKE ==>
        (?u. step_inst 0 C inst s = OK u /\ ~u.vs_halted) \/
        (stk <> [] /\ ?ir u. step_inst 0 C inst s = IntRet ir u))) ==>
  !k. k < n ==>
    case EL k (q0::qs) of JointConfig stk PG G tn fn inst s oms om hs hist =>
      lowered_mem_ok eom (w2n s.vs_initial_fmp) C fn inst s
Proof
  strip_tac >> gen_tac >> strip_tac >>
  `k <= LENGTH evs` by decide_tac >>
  drule_all_then assume_tac joint_trace_reachable_at >>
  qpat_x_assum `!j. j < n ==> _` (qspec_then `k` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  Cases_on `EL k (q0::qs)` >> simp[] >> strip_tac >>
  rename1 `active_inst fn inst s` >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  drule_all_then assume_tac joint_config_raw >>
  drule_then strip_assume_tac raw_reachable_members >>
  Cases_on `inst.inst_opcode = INVOKE` >-
    simp[lowered_mem_ok_def, inst_mem_ranges_def,
         source_memory_read_ranges_def, source_memory_write_ranges_def] >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (`inst.inst_opcode <> DRET` by
        (fs[o1_ctx_shape_def, o1_fn_shape_def, no_dret_def, EVERY_MEM] >>
         metis_tac[]) >>
      `inst_mem_ranges inst s = []` by
        (irule normal_terminator_mem_ranges_empty >> simp[] >>
         qexists_tac `C` >> metis_tac[]) >>
      simp[lowered_mem_ok_def]) >>
  drule_then (CONJUNCTS_THEN2 assume_tac (assume_tac o CONJUNCT1))
    generate_context_plan_spill_gap >>
  drule_then (CONJUNCTS_THEN2 assume_tac assume_tac)
    generate_context_plan_spill_coverage >>
  `eom = cpl.cp_max_static_eom` by metis_tac[optionTheory.SOME_11] >>
  `w2n s.vs_initial_fmp = cpl.cp_initial_fmp` by
    (drule raw_reachable_initial_fmp >> simp[LESS_MOD]) >>
  simp[] >> irule disjoint_ranges_lowered_mem_ok >> simp[] >>
  qexists_tac `cpl` >> simp[] >> metis_tac[]
QED
