Theory focusExitCorrect
Ancestors
  jointRequestCut frameJointTrace frameJointTransition jointTraceMemory
  codegenSymRel dftContractGas o1PassLift
  contextPlanLayoutProps contextRawReachable ctxLookupAgree dretDesugarDefs
  codegenRel contextCodegenRel o1PassContract unitMemInv
  venomExecSemantics venomInst arithmetic list words finite_map
  decodeStopReach[qualified,ignore_grammar] decodeAbortDefs o1CtxShapeProps frameJointRevert

Theorem joint_transition_not_run_end:
  !r ev h hs om oms fn tn G PG stk s C inst.
    inst.inst_opcode <> INVOKE /\
    (!fuel u. step_inst fuel C inst s = OK u ==> is_terminator inst.inst_opcode /\ u.vs_halted) /\
    (!fuel ir u. step_inst fuel C inst s = IntRet ir u ==> stk = []) ==>
    ~joint_transition C (JointConfig stk PG G tn fn inst s oms om hs h) ev r
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[Once joint_transition_cases] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem joint_trace_run_end_covers_raw:
  !t j g h hs om oms s inst fn tn G PG stk qs es q0 vs0 C.
    EVERY wf_function C.ctx_functions /\
    joint_trace vs0 C q0 es qs (JointConfig stk PG G tn fn inst s oms om hs h) /\
    inst.inst_opcode <> INVOKE /\
    (!fuel u. step_inst fuel C inst s = OK u ==> is_terminator inst.inst_opcode /\ u.vs_halted) /\
    (!fuel ir u. step_inst fuel C inst s = IntRet ir u ==> stk = []) /\
    raw_reachable vs0 C g j t ==>
    ?n stk' PG' G' tn' oms' om' hs' h'.
      n <= LENGTH es /\
      EL n (q0::qs) = JointConfig stk' PG' G' tn' g j t oms' om' hs' h'
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule raw_reachable_joint_trace >>
  disch_then (qx_choosel_then
    [`r0`, `fs`, `rs`, `bstk`, `bPG`, `bG`, `btn`, `boms`, `bom`, `bhs`, `bh`]
    assume_tac) >>
  qabbrev_tac `q = JointConfig stk PG G tn fn inst s oms om hs h` >>
  qabbrev_tac `r = JointConfig bstk bPG bG btn g j t boms bom bhs bh` >>
  `LENGTH fs <= LENGTH es` by
    (spose_not_then assume_tac >>
     `LENGTH es < LENGTH fs` by decide_tac >>
     `EL (LENGTH es) (q0::qs) = q` by metis_tac[joint_trace_endpoint] >>
     qspecl_then [`LENGTH (es:origin_event option list)`, `q0`, `es`, `qs`, `q`,
                  `r0`, `fs`, `rs`, `r`] mp_tac cut_joint_trace_execution_agrees >>
     impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
     Cases_on `EL (LENGTH es) (r0::rs)` >> simp[Abbr `q`] >> strip_tac >>
     rename1 `EL (LENGTH es) (r0::rs) =
       JointConfig astk aPG aG atn af ai au aoms aom ahs ah` >>
     gvs[] >>
     `!fuel ir u. step_inst fuel C inst s = IntRet ir u ==> astk = []` by
       (rpt strip_tac >> `stk = []` by metis_tac[] >> gvs[]) >>
     `joint_transition C (JointConfig astk aPG aG atn af ai au aoms aom ahs ah)
        (EL (LENGTH es) fs) (EL (SUC (LENGTH es)) (r0::rs))` by
       (mp_tac (Q.INST [`ctx` |-> `C`, `n` |-> `LENGTH es`,
                        `q0` |-> `r0`, `es` |-> `fs`, `qs` |-> `rs`,
                        `q` |-> `r`] (SPEC_ALL joint_trace_edge_at)) >> simp[]) >>
     rfs[] >> metis_tac[joint_transition_not_run_end]) >>
  `EL (LENGTH fs) (r0::rs) = r` by metis_tac[joint_trace_endpoint] >>
  qspecl_then [`LENGTH (fs:origin_event option list)`, `q0`, `es`, `qs`, `q`,
               `r0`, `fs`, `rs`, `r`] mp_tac cut_joint_trace_execution_agrees >>
  impl_tac >- simp[] >>
  Cases_on `EL (LENGTH fs) (q0::qs)` >> simp[Abbr `r`] >> strip_tac >>
  qexists_tac `LENGTH fs` >> simp[] >> metis_tac[]
QED

Theorem coverage_past_stop:
  !vs0 C q0 evs qs q g j t.
    EVERY wf_function C.ctx_functions /\
    joint_trace vs0 C q0 evs qs q /\ raw_reachable vs0 C g j t ==>
    (?n stk PG G tn oms om hs h.
       n <= LENGTH evs /\ EL n (q0::qs) = JointConfig stk PG G tn g j t oms om hs h) \/
    (?r0 fs rs stk PG G tn oms om hs h.
       joint_trace vs0 C r0 fs rs (JointConfig stk PG G tn g j t oms om hs h) /\
       LENGTH evs < LENGTH fs /\
       (case (q,EL (LENGTH evs) (r0::rs)) of
         (JointConfig a _ _ _ f i u _ _ _ _,
          JointConfig b _ _ _ f' i' u' _ _ _ _) =>
            MAP (\fr. (fr.cf_fn,fr.cf_inst,fr.cf_state)) a =
            MAP (\fr. (fr.cf_fn,fr.cf_inst,fr.cf_state)) b /\
            f = f' /\ i = i' /\ u = u'))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule raw_reachable_joint_trace >>
  disch_then (qx_choosel_then
    [`r0`, `fs`, `rs`, `stk`, `PG`, `G`, `tn`, `oms`, `om`, `hs`, `h`]
    assume_tac) >>
  qabbrev_tac `r = JointConfig stk PG G tn g j t oms om hs h` >>
  Cases_on `LENGTH fs <= LENGTH evs`
  >- (disj1_tac >>
      `EL (LENGTH fs) (r0::rs) = r` by metis_tac[joint_trace_endpoint] >>
      qspecl_then [`LENGTH (fs:origin_event option list)`,
        `q0`, `evs`, `qs`, `q`, `r0`, `fs`, `rs`, `r`]
        mp_tac cut_joint_trace_execution_agrees >>
      impl_tac >- simp[] >>
      Cases_on `EL (LENGTH fs) (q0::qs)` >> simp[Abbr `r`] >> strip_tac >>
      qexists_tac `LENGTH fs` >> simp[] >> metis_tac[]) >>
  disj2_tac >>
  qexistsl [`r0`, `fs`, `rs`, `stk`, `PG`, `G`, `tn`, `oms`, `om`, `hs`, `h`] >>
  conj_tac >- simp[Abbr `r`] >>
  `LENGTH evs < LENGTH fs` by decide_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `EL (LENGTH evs) (q0::qs) = q` by metis_tac[joint_trace_endpoint] >>
  qspecl_then [`LENGTH (evs:origin_event option list)`,
    `q0`, `evs`, `qs`, `q`, `r0`, `fs`, `rs`, `r`]
    mp_tac cut_joint_trace_execution_agrees >>
  simp[]
QED

Theorem run_end_decode_read_stop:
  !h hs om oms s inst fn tn G PG stk qs evs q0 vs0 eom C.
    o1_ctx_shape C /\
    joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\
    decode_read_at fn inst s ==>
    (!g j t. raw_reachable vs0 C g j t ==>
      (?n stk' PG' G' tn' oms' om' hs' h'.
         n < LENGTH evs /\
         EL n (q0::qs) = JointConfig stk' PG' G' tn' g j t oms' om' hs' h') \/
      lowered_mem_fact eom C g j t)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[o1_ctx_shape_wf_functions] >>
  `EL (LENGTH evs) (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h`
    by metis_tac[joint_trace_endpoint] >>
  qspecl_then [`vs0`, `C`, `q0`, `evs`, `qs`,
    `JointConfig stk PG G tn fn inst s oms om hs h`, `g`, `j`, `t`]
    mp_tac coverage_past_stop >>
  asm_rewrite_tac[] >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`n`, `rStk`, `rPG`, `rG`, `rTn`, `rOms`, `rOm`, `rHs`, `rH`]
      (map_every assume_tac o CONJUNCTS))
    (qx_choosel_then [`r0`, `fs`, `rs`, `rStk`, `rPG`, `rG`, `rTn`, `rOms`, `rOm`, `rHs`, `rH`]
      (map_every assume_tac o CONJUNCTS)))
  >- (Cases_on `n < LENGTH evs`
      >- (disj1_tac >> qexistsl [`n`, `rStk`, `rPG`, `rG`, `rTn`, `rOms`, `rOm`, `rHs`, `rH`] >> simp[]) >>
      `n = LENGTH evs` by decide_tac >>
      gvs[lowered_mem_fact_def, lowered_mem_ok_def]) >>
  disj2_tac >>
  `joint_config_reachable vs0 C (JointConfig stk PG G tn fn inst s oms om hs h)` by
    metis_tac[joint_trace_reachable_at, LESS_EQ_REFL] >>
  drule_all_then (assume_tac o CONJUNCT1) joint_reachable_forwarding_control >>
  qpat_assum `decode_read_at fn inst s`
    (qx_choose_then `bb` (assume_tac o CONJUNCT1) o CONJUNCT2 o
     PURE_REWRITE_RULE [decode_read_at_def]) >>
  Cases_on `EL (LENGTH evs) (r0::rs)` >> gvs[] >>
  rename1 `EL (LENGTH evs) (r0::rs) =
    JointConfig aStk aPG aG aTn fn inst s aOms aOm aHs aH` >>
  mp_tac (Q.INST [`q0` |-> `r0`, `es` |-> `fs`, `qs` |-> `rs`,
    `q` |-> `JointConfig rStk rPG rG rTn g j t rOms rOm rHs rH`,
    `stk` |-> `aStk`, `PG` |-> `aPG`, `G` |-> `aG`, `tn` |-> `aTn`,
    `oms` |-> `aOms`, `om` |-> `aOm`, `hs` |-> `aHs`, `h` |-> `aH`]
    (Q.SPECL [`LENGTH (fs:origin_event option list)`, `LENGTH (evs:origin_event option list)`]
      joint_trace_decode_read_suffix)) >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
  `EL (LENGTH fs) (r0::rs) = JointConfig rStk rPG rG rTn g j t rOms rOm rHs rH`
    by metis_tac[joint_trace_endpoint] >>
  asm_rewrite_tac[] >> simp[] >> strip_tac
  >- simp[lowered_mem_fact_def, lowered_mem_ok_def] >>
  qpat_x_assum `g = fn` SUBST_ALL_TAC >>
  drule_then assume_tac raw_reachable_active >>
  drule_all_then assume_tac forwarding_active_lookup >>
  drule_all_then (mp_tac o CONJUNCT1) decodeStopReachTheory.decode_suffix_pure_head >>
  simp[pure_decode_opcode_def, operand_only_opcode_def] >> strip_tac >>
  gvs[lowered_mem_fact_def, lowered_mem_ok_def, inst_mem_ranges_def,
      source_memory_read_ranges_def, source_memory_write_ranges_def]
QED

Theorem run_end_forwarding_stop:
  !h hs om oms s inst fn tn G PG stk qs evs q0 vs0 eom C.
    o1_ctx_shape C /\
    joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\
    in_revert_forward fn s ==>
    (!g j t. raw_reachable vs0 C g j t ==>
      (?n stk' PG' G' tn' oms' om' hs' h'.
         n < LENGTH evs /\
         EL n (q0::qs) = JointConfig stk' PG' G' tn' g j t oms' om' hs' h') \/
      lowered_mem_fact eom C g j t)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[o1_ctx_shape_wf_functions] >>
  `EL (LENGTH evs) (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h`
    by metis_tac[joint_trace_endpoint] >>
  qspecl_then [`vs0`, `C`, `q0`, `evs`, `qs`,
    `JointConfig stk PG G tn fn inst s oms om hs h`, `g`, `j`, `t`]
    mp_tac coverage_past_stop >>
  asm_rewrite_tac[] >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`n`, `rStk`, `rPG`, `rG`, `rTn`, `rOms`, `rOm`, `rHs`, `rH`]
      (map_every assume_tac o CONJUNCTS))
    (qx_choosel_then [`r0`, `fs`, `rs`, `rStk`, `rPG`, `rG`, `rTn`, `rOms`, `rOm`, `rHs`, `rH`]
      (map_every assume_tac o CONJUNCTS)))
  >- (Cases_on `n < LENGTH evs`
      >- (disj1_tac >> qexistsl [`n`, `rStk`, `rPG`, `rG`, `rTn`, `rOms`, `rOm`, `rHs`, `rH`] >> simp[]) >>
      `n = LENGTH evs` by decide_tac >>
      gvs[lowered_mem_fact_def, lowered_mem_ok_def]) >>
  disj2_tac >>
  `joint_config_reachable vs0 C (JointConfig stk PG G tn fn inst s oms om hs h)` by
    metis_tac[joint_trace_reachable_at, LESS_EQ_REFL] >>
  drule_all_then (assume_tac o CONJUNCT1) joint_reachable_forwarding_control >>
  qpat_assum `in_revert_forward fn s`
    (qx_choose_then `bb` (assume_tac o CONJUNCT1) o
     PURE_REWRITE_RULE [in_revert_forward_def]) >>
  Cases_on `EL (LENGTH evs) (r0::rs)` >> gvs[] >>
  rename1 `EL (LENGTH evs) (r0::rs) =
    JointConfig aStk aPG aG aTn fn inst s aOms aOm aHs aH` >>
  Q.SUBGOAL_THEN `?a b. joint_revert_suffix fn bb a b (EL (LENGTH evs) (r0::rs))`
    (qx_choosel_then [`a`, `b`] assume_tac)
  >- (qpat_x_assum `in_revert_forward fn s` mp_tac >>
      simp[in_revert_forward_def, revert_forward_at_def, joint_revert_suffix_def] >>
      disch_then (qx_choose_then `other` DISJ_CASES_TAC)
      >- (qexistsl [`s.vs_inst_idx`, `other`] >> simp[] >>
          fs[revert_forward_pair_def] >> decide_tac) >>
      qexistsl [`other`, `s.vs_inst_idx`] >> simp[] >>
      fs[revert_forward_pair_def] >> decide_tac) >>
  mp_tac (Q.INST [`q0` |-> `r0`, `es` |-> `fs`, `qs` |-> `rs`,
    `q` |-> `JointConfig rStk rPG rG rTn g j t rOms rOm rHs rH`,
    `i` |-> `a`, `r` |-> `b`]
    (Q.SPECL [`LENGTH (fs:origin_event option list)`, `LENGTH (evs:origin_event option list)`]
      joint_trace_revert_suffix)) >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
  `EL (LENGTH fs) (r0::rs) = JointConfig rStk rPG rG rTn g j t rOms rOm rHs rH`
    by metis_tac[joint_trace_endpoint] >>
  asm_rewrite_tac[joint_revert_suffix_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `g = fn` SUBST_ALL_TAC >>
  Cases_on `t.vs_inst_idx = a \/ t.vs_inst_idx = b`
  >- (simp[lowered_mem_fact_def, lowered_mem_ok_def] >>
      disj1_tac >> metis_tac[in_revert_forward_def, revert_forward_at_def]) >>
  `a < t.vs_inst_idx /\ t.vs_inst_idx < b` by decide_tac >>
  drule_then assume_tac raw_reachable_active >>
  drule_all_then assume_tac forwarding_active_lookup >>
  `j.inst_opcode = ASSIGN` by
    (qpat_assum `revert_forward_pair bb a b` mp_tac >>
     PURE_REWRITE_TAC [revert_forward_pair_def] >>
     disch_then (drule_all_then ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)) >>
  simp[lowered_mem_fact_def, lowered_mem_ok_def, inst_mem_ranges_def,
       source_memory_read_ranges_def, source_memory_write_ranges_def]
QED

Theorem run_end_halting_or_error:
  !h hs om oms s inst fn tn G PG stk qs evs q0 vs0 eom cpl C.
    o1_ctx_shape C /\ generate_context_plan C = SOME cpl /\
    max_live_eom C = SOME eom /\ vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
    joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\
    inst.inst_opcode <> INVOKE /\
    ((?u. step_inst 0 C inst s = Halt u) \/ (?ex u. step_inst 0 C inst s = Abort ex u) \/
     (?err. step_inst 0 C inst s = Error err)) /\
    ((~is_terminator inst.inst_opcode \/ MEM inst.inst_opcode [RETURN; REVERT]) ==>
      source_memory_reads_disjoint cpl inst s /\
      context_source_memory_writes_disjoint cpl inst s) ==>
    (!g j t. raw_reachable vs0 C g j t ==>
      (?n stk' PG' G' tn' oms' om' hs' h'.
         n < LENGTH evs /\
         EL n (q0::qs) = JointConfig stk' PG' G' tn' g j t oms' om' hs' h') \/
      lowered_mem_fact eom C g j t)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[o1_ctx_shape_wf_functions] >>
  `(!fuel u. step_inst fuel C inst s = OK u ==> is_terminator inst.inst_opcode /\ u.vs_halted) /\
   (!fuel ir u. step_inst fuel C inst s = IntRet ir u ==> stk = [])` by
    (gvs[step_inst_non_invoke] >> metis_tac[]) >>
  qpat_x_assum `(?u. step_inst 0 C inst s = Halt u) \/ _` kall_tac >>
  qspecl_then [`t`, `j`, `g`, `h`, `hs`, `om`, `oms`, `s`, `inst`,
    `fn`, `tn`, `G`, `PG`, `stk`, `qs`, `evs`, `q0`, `vs0`, `C`]
    mp_tac joint_trace_run_end_covers_raw >>
  asm_rewrite_tac[] >>
  disch_then (qx_choosel_then
    [`n`, `rStk`, `rPG`, `rG`, `rTn`, `rOms`, `rOm`, `rHs`, `rH`]
    (map_every assume_tac o CONJUNCTS)) >>
  Cases_on `n < LENGTH evs`
  >- (disj1_tac >> qexistsl [`n`, `rStk`, `rPG`, `rG`, `rTn`, `rOms`, `rOm`, `rHs`, `rH`] >> simp[]) >>
  `n = LENGTH evs` by decide_tac >>
  `EL (LENGTH evs) (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h`
    by metis_tac[joint_trace_endpoint] >>
  disj2_tac >> gvs[lowered_mem_fact_def] >>
  Cases_on `~is_terminator inst.inst_opcode \/ MEM inst.inst_opcode [RETURN; REVERT]`
  >- (drule_then strip_assume_tac generate_context_plan_spill_gap >>
      drule_then (CONJUNCTS_THEN2 assume_tac assume_tac) generate_context_plan_spill_coverage >>
      `w2n s.vs_initial_fmp = cpl.cp_initial_fmp` by
        (drule raw_reachable_initial_fmp >> simp[LESS_MOD]) >>
      `eom = cpl.cp_max_static_eom` by metis_tac[optionTheory.SOME_11] >>
      asm_rewrite_tac[] >> irule disjoint_ranges_lowered_mem_ok >> simp[] >>
      qexists_tac `cpl` >> fs[] >> metis_tac[]) >>
  `inst.inst_opcode <> DRET` by
    (drule_then strip_assume_tac raw_reachable_members >>
     fs[o1_ctx_shape_def, o1_fn_shape_def, no_dret_def, EVERY_MEM] >> metis_tac[]) >>
  qspec_then `inst.inst_opcode` mp_tac terminator_opcode_cases >>
  impl_tac >- fs[] >>
  strip_tac >>
  gvs[lowered_mem_ok_def, inst_mem_ranges_def, source_memory_read_ranges_def,
      source_memory_write_ranges_def]
QED

Theorem joint_trace_run_end_gives_codegen_guards:
  !fin guarded h hs om oms s inst fn tn G PG stk qs evs q0 asm_lo vs0 eom cpl C.
    o1_ctx_shape C /\ generate_context_plan C = SOME cpl /\
    max_live_eom C = SOME eom /\ vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
    (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP asm_lo l)) /\
    joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\
    (!k. k < LENGTH evs ==>
      case EL k (q0::qs) of JointConfig stk' PG' G' tn' fn' inst' s' oms' om' hs' h' =>
        ~in_revert_forward fn' s' /\
        (inst'.inst_opcode <> INVOKE /\ ~is_terminator inst'.inst_opcode ==>
          source_memory_reads_disjoint cpl inst' s' /\
          context_source_memory_writes_disjoint cpl inst' s') /\
        ((guarded \/ fin = asm_opt_finalizer) ==>
          !dst x sz src off.
            inst'.inst_opcode = CODECOPY /\ inst'.inst_operands = [dst; Var x; sz] /\
            code_end_var fn' x /\ eval_operand (Var x) s' = SOME src /\
            FLOOKUP asm_lo "code_end" = SOME off ==>
            w2n (src - n2w off) < dimword (:256) DIV 2) /\
        active_inst fn' inst' s' /\
        (inst'.inst_opcode = INVOKE ==>
          ?nm ops callee args ent.
            decode_invoke inst' = SOME (nm,ops) /\
            lookup_function nm C.ctx_functions = SOME callee /\
            eval_operands ops s' = SOME args /\ setup_callee callee args s' = SOME ent) /\
        (inst'.inst_opcode <> INVOKE ==>
          (?u. step_inst 0 C inst' s' = OK u /\ ~u.vs_halted) \/
          (stk' <> [] /\ ?ir u. step_inst 0 C inst' s' = IntRet ir u))) /\
    inst.inst_opcode <> INVOKE /\
    ((?u. step_inst 0 C inst s = Halt u) \/ (?ex u. step_inst 0 C inst s = Abort ex u)) /\
    ~in_revert_forward fn s /\
    ((~is_terminator inst.inst_opcode \/ MEM inst.inst_opcode [RETURN; REVERT]) ==>
      source_memory_reads_disjoint cpl inst s /\
      context_source_memory_writes_disjoint cpl inst s) /\
    ((guarded \/ fin = asm_opt_finalizer) ==>
      !dst x sz src off.
        inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; Var x; sz] /\
        code_end_var fn x /\ eval_operand (Var x) s = SOME src /\
        FLOOKUP asm_lo "code_end" = SOME off ==>
        w2n (src - n2w off) < dimword (:256) DIV 2) ==>
    o1_lowered_inv C vs0 /\
    ((guarded \/ fin = asm_opt_finalizer) ==> code_end_offset_ok (raw_reachable vs0) C)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac o1_ctx_shape_wf_functions >>
  `!fuel u. step_inst fuel C inst s <> OK u` by
    (gvs[step_inst_non_invoke] >> metis_tac[]) >>
  `!fuel ir u. step_inst fuel C inst s <> IntRet ir u` by
    (gvs[step_inst_non_invoke] >> metis_tac[]) >>
  qpat_x_assum `(?u. step_inst 0 C inst s = Halt u) \/ _` kall_tac >>
  `!g j t. raw_reachable vs0 C g j t ==>
     ?n stk' PG' G' tn' oms' om' hs' h'.
       n <= LENGTH evs /\
       EL n (q0::qs) = JointConfig stk' PG' G' tn' g j t oms' om' hs' h'` by
    (rpt strip_tac >>
     qspecl_then [`t`, `j`, `g`, `h`, `hs`, `om`, `oms`, `s`, `inst`, `fn`,
       `tn`, `G`, `PG`, `stk`, `qs`, `evs`, `q0`, `vs0`, `C`]
       mp_tac joint_trace_run_end_covers_raw >> simp[]) >>
  `EL (LENGTH evs) (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h` by
    metis_tac[joint_trace_endpoint] >>
  conj_tac
  >- (simp[o1_lowered_inv_def, mem_inv_raw_reachable, lowered_mem_fact_def] >>
      conj_tac >-
        (qpat_x_assum `joint_trace _ _ _ _ _ _` mp_tac >>
         simp[joint_trace_def, Once joint_initial_cases] >> metis_tac[]) >>
      rpt gen_tac >> strip_tac >>
      first_assum (drule_then strip_assume_tac) >>
      rename1 `n <= LENGTH evs` >>
      Cases_on `n < LENGTH evs`
      >- (`!k. k < LENGTH evs ==>
           case EL k (q0::qs) of JointConfig stk' PG' G' tn' f i u oms' om' hs' h' =>
             lowered_mem_ok eom (w2n u.vs_initial_fmp) C f i u` by
            (mp_tac (Q.INST [`n` |-> `LENGTH evs`,
                `q` |-> `JointConfig stk PG G tn fn inst s oms om hs h`]
                joint_trace_lowered_mem_ok_before) >>
             simp[] >> impl_tac >- (rpt strip_tac >>
             qpat_x_assum `!l. l < LENGTH evs ==> _` (qspec_then `k` mp_tac) >>
             Cases_on `EL k (q0::qs)` >> simp[]) >>
             simp[]) >>
          qpat_x_assum `!k. k < LENGTH evs ==> _` (qspec_then `n` mp_tac) >>
          simp[]) >>
      `n = LENGTH evs` by decide_tac >> fs[] >>
      `inst.inst_opcode <> DRET` by
        (drule_then strip_assume_tac raw_reachable_members >>
         fs[o1_ctx_shape_def, o1_fn_shape_def, no_dret_def, EVERY_MEM] >>
         metis_tac[]) >>
      Cases_on `~is_terminator inst.inst_opcode \/ MEM inst.inst_opcode [RETURN;REVERT]`
      >- (drule_then strip_assume_tac generate_context_plan_spill_gap >>
          drule_then (CONJUNCTS_THEN2 assume_tac assume_tac)
            generate_context_plan_spill_coverage >>
          `w2n s.vs_initial_fmp = cpl.cp_initial_fmp` by
            (drule raw_reachable_initial_fmp >> simp[LESS_MOD]) >>
          `eom = cpl.cp_max_static_eom` by metis_tac[optionTheory.SOME_11] >>
          asm_rewrite_tac[] >>
          irule disjoint_ranges_lowered_mem_ok >> simp[] >>
          qexists_tac `cpl` >> fs[] >> metis_tac[]) >>
      qspec_then `inst.inst_opcode` mp_tac terminator_opcode_cases >>
      impl_tac >- fs[] >>
      strip_tac >>
      gvs[lowered_mem_ok_def, inst_mem_ranges_def, source_memory_read_ranges_def,
          source_memory_write_ranges_def]) >>
  pure_rewrite_tac[code_end_offset_ok_def] >> disch_tac >> rpt gen_tac >> strip_tac >>
  rename1 `raw_reachable vs0 C g j t` >>
  first_assum (drule_then strip_assume_tac) >>
  rename1 `n <= LENGTH evs` >>
  `t.vs_labels = vs0.vs_labels` by metis_tac[raw_reachable_labels] >>
  Cases_on `FLOOKUP asm_lo "code_end"` >>
  qpat_x_assum `!l. FLOOKUP vs0.vs_labels l = _` (qspec_then `"code_end"` mp_tac) >>
  fs[] >> strip_tac >>
  (Cases_on `n < LENGTH evs`
   >- (qpat_x_assum `!k. k < LENGTH evs ==> _` (qspec_then `n` mp_tac) >>
       simp[] >> metis_tac[]) >>
   `n = LENGTH evs` by decide_tac >> gvs[] >> metis_tac[])
QED
