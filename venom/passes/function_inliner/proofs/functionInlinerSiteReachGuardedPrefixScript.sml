Theory functionInlinerSiteReachGuardedPrefix
Ancestors
  functionInlinerSiteReachRewrite[qualified,ignore_grammar]
  functionInlinerSiteReachNextPrefix functionInlinerSiteReachBranchPrefix
  functionInlinerSiteReachCopyPrefix functionInlinerSiteReachPopPrefix
  functionInlinerSiteReachPrefix functionInlinerSiteReachSync functionInlinerSiteReachCalls
  functionInlinerSiteReachTargetShape functionInlinerSiteReachForward functionInlinerSiteReachScalar
  functionInlinerSiteRun functionInlinerSiteGuard functionInlinerSiteInv
  functionInlinerSiteShape functionInlinerContract ptrDiscipline
  o1ContractSimplifyCfgSrcFrame opcodeClass o1PassContract venomInst finite_map pred_set list words

Theorem inl_reach_prefix_copy_headroom[local]:
  inl_reach_prefix_copies vs C C' lo D site s first w t k g cf stk /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\ inliner_headroom_at C' t.rc_state ==>
  inliner_headroom_at C s.rc_state
Proof
  simp[inl_reach_prefix_copies_def] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `w.rw_frame.if_state = s.rc_state` by gvs[inl_reach_aligned_def, inl_site_boundary_def] >>
  `inliner_headroom_at C w.rw_frame.if_state` by
    (drule_all inl_reach_headroom_from_relation >> simp[]) >>
  metis_tac[]
QED

Theorem inl_reach_prefix_copy_kind:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\ inliner_headroom_at C' t.rc_state /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\ inl_reach_prefix_copies vs C C' lo D site s first w t k g cf stk ==>
  (t.rc_inst.inst_opcode = ASSIGN /\ ?a. t.rc_inst.inst_operands = [a]) \/
  (t.rc_inst.inst_opcode = JMP /\ t.rc_inst.inst_operands = [Label site.site_return])
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac inl_reach_prefix_copy_headroom >>
  qhdtm_x_assum `inl_reach_prefix_copies` (strip_assume_tac o REWRITE_RULE[inl_reach_prefix_copies_def]) >>
  drule_all functionInlinerSiteReachRewriteTheory.inl_reach_return_copy_opcode >>
  Cases_on `k < LENGTH cf.cf_inst.inst_outputs` >> simp[]
QED

Theorem inl_reach_prefix_control_aligned:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\ inliner_headroom_at C' t.rc_state /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\ inl_reach_active t /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  inl_reach_prefix vs C C' lo D site t /\
  (t.rc_inst.inst_opcode = INVOKE \/ (?fuel ret post. step_inst fuel C' t.rc_inst t.rc_state = IntRet ret post) \/
   (?fuel post. step_inst fuel C' t.rc_inst t.rc_state = Halt post)) ==>
  inl_reach_prefix_aligned vs C C' lo D site t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `inl_reach_prefix` (strip_assume_tac o REWRITE_RULE[inl_reach_prefix_def])
  >- (drule_all inl_reach_prefix_copy_kind >> strip_tac >>
      qpat_x_assum `t.rc_inst.inst_opcode = INVOKE \/ _` strip_assume_tac >>
      fs[] >> imp_res_tac step_inst_intret_opcodes >> imp_res_tac step_inst_halt_opcodes >> gvs[MEM]) >>
  drule_all inl_reach_forward_closed >> simp[] >> metis_tac[]
QED

Theorem inl_reach_prefix_covered:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  C' = C with ctx_functions := fns /\ inl_site_layout C C' id ist ist' site /\
  fn_entry_label site.site_callee = SOME lbl /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs ==>
  !stk PG G tn fn i st. inliner_checked_reachable vs C' stk PG G tn fn i st ==>
     inl_reach_prefix vs C C' lo D site
       <|rc_stack := stk; rc_params := PG; rc_prov := G; rc_taint := tn;
         rc_fn := fn; rc_inst := i; rc_state := st|>
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY wf_function C.ctx_functions` by metis_tac[functionInlinerSiteShapeTheory.inliner_shape_context_functions, inliner_guarded_shape_ptr] >>
  `ctx_has_dalloca C ==> ctx_has_dalloca C'` by
    (strip_tac >> drule_all inline_at_site_has_dalloca >> simp[]) >>
  `!Q vs0 ctx stk PG G tn fn i st. frame_reachable_while F Q vs0 ctx stk PG G tn fn i st ==>
      vs0 = vs /\ ctx = C' /\
      Q = (\G tn fn inst s. inliner_allocation_fits vs C' inst s /\
                            inliner_headroom_at C' s /\ ~cut_safe_decode_stop G tn fn s) /\
      vs.vs_alloca_next < dimword (:256) /\
      (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
      inl_reach_prefix vs C C' lo D site
        <|rc_stack := stk; rc_params := PG; rc_prov := G; rc_taint := tn;
          rc_fn := fn; rc_inst := i; rc_state := st|>` suffices_by simp[inliner_checked_reachable_def] >>
  ho_match_mp_tac frame_reachable_while_strongind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >> gvs[]
  >- (irule inl_reach_prefix_entry >> simp[] >> metis_tac[]) >>
  qmatch_asmsub_abbrev_tac `inl_reach_prefix _ _ _ _ _ _ t` >>
  `inliner_checked_reachable vs (C with ctx_functions := fns) t.rc_stack
     t.rc_params t.rc_prov t.rc_taint t.rc_fn t.rc_inst t.rc_state` by
    simp[Abbr `t`, inliner_checked_reachable_def] >>
  `inl_reach_guarded vs (C with ctx_functions := fns) t` by
    (simp[inl_reach_guarded_def] >> metis_tac[inliner_checked_reachable_guarded]) >>
  `inliner_headroom_at (C with ctx_functions := fns) t.rc_state /\
   ~cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state` by
    simp[Abbr `t`] >>

  drule_all inl_reach_guarded_target_shape >> strip_tac
  >- (qsuff_tac `inl_reach_prefix vs C (C with ctx_functions := fns) lo D site
           (inl_reach_scalar_advance t i' s')`
      >- simp[Abbr `t`,inl_reach_scalar_advance_def] >>
      `inliner_allocation_fits vs (C with ctx_functions := fns) t.rc_inst t.rc_state /\
       ~is_terminator t.rc_inst.inst_opcode /\ t.rc_inst.inst_opcode <> INVOKE /\
       step_inst fuel (C with ctx_functions := fns) t.rc_inst t.rc_state = OK s' /\
       active_inst t.rc_fn i' (s' with vs_inst_idx := SUC t.rc_state.vs_inst_idx)` by simp[Abbr `t`] >>
      qhdtm_x_assum `inl_reach_prefix` (strip_assume_tac o REWRITE_RULE[inl_reach_prefix_def])
      >- (qhdtm_x_assum `inl_reach_prefix_aligned`
            (strip_assume_tac o REWRITE_RULE[inl_reach_prefix_aligned_def]) >>
          drule_all_then strip_assume_tac inl_reach_aligned_source_checked >>
          `~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state` by metis_tac[] >>
          drule_all (SIMP_RULE bool_ss []
            (Q.INST [`C'` |-> `C with ctx_functions := fns`] inl_reach_prefix_next_aligned)) >>
          disch_then ACCEPT_TAC)
      >- (drule_all_then assume_tac inl_reach_prefix_copy_headroom >>
          drule_all inl_reach_prefix_copy_next >> simp[]) >>
      simp[inl_reach_prefix_def] >> disj2_tac >> disj2_tac >>
      drule_all inl_reach_forward_closed >>
      disch_then (qspec_then `C with ctx_functions := fns`
        (mp_tac o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)) >>
      disch_then (qspecl_then [`fuel`,`s'`] mp_tac) >>
      simp[] >> disch_then (qspec_then `inl_reach_scalar_advance t i' s'` mp_tac) >>
      simp[inl_reach_scalar_advance_def])
  >- (qsuff_tac `inl_reach_prefix vs C (C with ctx_functions := fns) lo D site
           (t with <|rc_state := st'; rc_inst := i'; rc_prov := entry_prov t.rc_fn s' t.rc_prov;
                    rc_taint := entry_taint_vars t.rc_fn s' t.rc_taint|>)`
      >- simp[Abbr `t`] >>
      `is_terminator t.rc_inst.inst_opcode /\ step_inst fuel (C with ctx_functions := fns) t.rc_inst t.rc_state = OK s' /\
       ~s'.vs_halted /\ enters_block t.rc_fn s' st' /\ active_inst t.rc_fn i' st'` by simp[Abbr `t`] >>
      qhdtm_x_assum `inl_reach_prefix` (strip_assume_tac o REWRITE_RULE[inl_reach_prefix_def])
      >- (qhdtm_x_assum `inl_reach_prefix_aligned`
            (strip_assume_tac o REWRITE_RULE[inl_reach_prefix_aligned_def]) >>
          drule_all_then strip_assume_tac inl_reach_aligned_source_checked >>
          `~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state` by metis_tac[] >>
          drule_all inl_reach_prefix_branch_aligned >> simp[])
      >- (drule_all inl_reach_prefix_copy_kind >> strip_tac
          >- fs[is_terminator_def] >>
          drule_all_then assume_tac inl_reach_prefix_copy_headroom >>
          drule_all inl_reach_prefix_copy_jump >> simp[]) >>
      drule_all inl_reach_forward_closed >>
      disch_then (qspec_then `C with ctx_functions := fns`
        (mp_tac o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)) >>
      disch_then (qspecl_then [`fuel`,`s'`] mp_tac) >> simp[])
  >- (qsuff_tac `inl_reach_prefix vs C (C with ctx_functions := fns) lo D site
           (inl_reach_call_cursor t ops fn' i' st')`
      >- simp[Abbr `t`,inl_reach_call_cursor_def,inl_reach_call_frame_def] >>
      `t.rc_inst.inst_opcode = INVOKE` by simp[Abbr `t`] >>
      `inl_reach_prefix_aligned vs C (C with ctx_functions := fns) lo D site t` by
        (irule inl_reach_prefix_control_aligned >> simp[] >> metis_tac[]) >>
      irule inl_reach_prefix_call_aligned >> simp[Abbr `t`] >> metis_tac[]) >>
  qsuff_tac `inl_reach_prefix vs C (C with ctx_functions := fns) lo D site
          (inl_reach_return_cursor t f stk i' s')`
  >- simp[Abbr `t`,inl_reach_return_cursor_def,LET_THM] >>
  `t.rc_stack = f::stk /\
   step_inst fuel (C with ctx_functions := fns) t.rc_inst t.rc_state = IntRet ret s_end` by
    simp[Abbr `t`] >>
  Q.SUBGOAL_THEN `t.rc_inst.inst_opcode = INVOKE \/
    (?fuel ret post. step_inst fuel (C with ctx_functions := fns) t.rc_inst t.rc_state = IntRet ret post) \/
    (?fuel post. step_inst fuel (C with ctx_functions := fns) t.rc_inst t.rc_state = Halt post)` assume_tac
  >- (disj2_tac >> disj1_tac >> qexistsl_tac [`fuel`,`ret`,`s_end`] >> simp[]) >>
  drule_all_then assume_tac inl_reach_prefix_control_aligned >>
  drule_all inl_reach_prefix_ret_aligned >> disch_then ACCEPT_TAC
QED
