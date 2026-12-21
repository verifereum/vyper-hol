Theory o2DseStaleSupplier
Ancestors
  o2DseStale functionInlinerRestoreContract o2PtrRow o2PtrRunDriver
  o2PassContract unitShapeDefs unitMemInv venomState venomInst finite_map list
  frameOriginHistoryPreservation venomExecProofs venomExecProps pred_set
  loweringBudgetDallocaWindows functionInlinerRestoreDiscipline relation words
  lowerDloadPtrRawReachable frameAllocationOwnership decodeStopReach
  frameExecutionHistory ptrDiscipline ptrDisciplineEmptyTaint frameHistoryDefinitions arithmetic
  venomWf o2UnitShapeDefs contextCodegenRel ptrSafeRun venomInstProps
  loweringCallBudgetHistory fmpRestoreCheck frameRawEndpoints
  fmpRestoreRuntime simplifyCfgSimTools
  lowerDloadPtrDalloca taintAgree unitTransformDefs functionInlinerSiteGuard
  runtimeProvenanceSources ctxLookupAgreeHelpers contextActiveInstProps
  o2FrameFmpFloor frameHistoryCfg o2PtrProvenance
  o1ContractSimplifyCfgSrcFrame lowerDloadDescriptorObservation
  pointerConfinedProps pointerConfinedDefs lowerDloadPtrClosure
  frameCfgBoundary functionInlinerScopedBoundaryCfg o1FrameLockstep venomExecSemantics

val o2_stale_run_ok_from_restore_statement =
  ``EVERY inl_restore_discipline C.ctx_functions /\
    o1_ctx_shape_at ShapeO2 C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\ mem_inv raw_mem_ok C vs ==>
    o2_stale_run_ok C vs``

val _ =
  if type_of o2_stale_run_ok_from_restore_statement = bool then ()
  else raise Fail "statement is not a bool"

val dse_stale_step_clear_statement =
  ``inst.inst_opcode <> DALLOCA /\
    (!v. v IN stale ==> ~MEM (Var v) inst.inst_operands) ==>
    dse_stale_step G stale inst s = stale DIFF set inst.inst_outputs``

val dse_stale_phis_clear_statement =
  ``!insts.
    (!i v. MEM i insts /\ i.inst_opcode = PHI /\ v IN stale ==>
           ~MEM (Var v) i.inst_operands) ==>
    dse_stale_phis prev stale insts = stale DIFF origin_phi_writes insts``

val _ =
  if List.all (fn tm => type_of tm = bool)
       [dse_stale_step_clear_statement, dse_stale_phis_clear_statement]
  then () else raise Fail "statement is not a bool"

Triviality dse_stale_step_clear:
  ^dse_stale_step_clear_statement
Proof
  strip_tac >> simp[dse_stale_step_def] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `inst.inst_outputs` >> simp[] >>
  rename1 `inst.inst_outputs = out::outs` >> Cases_on `outs` >> simp[] >>
  Cases_on `FIND (\op. IS_SOME (op_prov G op)) inst.inst_operands` >> simp[] >>
  rename1 `FIND _ _ = SOME addr` >> Cases_on `addr` >> gvs[] >>
  metis_tac[venomExecPropsTheory.FIND_MEM]
QED

Triviality dse_stale_phis_clear:
  ^dse_stale_phis_clear_statement
Proof
  Induct >> simp[dse_stale_phis_def, origin_phi_writes_def] >>
  rpt strip_tac >> IF_CASES_TAC >> gvs[] >>
  Cases_on `h.inst_outputs` >> simp[GSYM DIFF_UNION, UNION_COMM] >>
  rename1 `h.inst_outputs = out::outs` >>
  Cases_on `outs` >> simp[GSYM DIFF_UNION, UNION_COMM] >>
  Cases_on `prev` >> simp[GSYM DIFF_UNION, UNION_COMM] >>
  rename1 `resolve_phi lbl h.inst_operands` >>
  Cases_on `resolve_phi lbl h.inst_operands` >>
  simp[GSYM DIFF_UNION, UNION_COMM] >>
  rename1 `resolve_phi _ _ = SOME addr` >>
  Cases_on `addr` >> gvs[GSYM DIFF_UNION, UNION_COMM] >>
  metis_tac[resolve_phi_MEM_el]
QED

Overload dse_restore_discarded[local] =
  ``\fn s v.
    ?opening a mids closing r root.
      extend_restore_ok fn.fn_blocks opening a mids closing r /\
      inl_restore_confined fn opening a mids closing r /\
      (EL a opening.bb_instructions).inst_outputs = [root] /\
      v IN pointer_derived_vars fn {root} /\
      inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root}) /\
      RTC (inl_restore_unwritten_edge fn v)
        (closing.bb_label,SUC r) (s.vs_current_bb,s.vs_inst_idx)``

Overload dse_restore_protected[local] =
  ``\fn opening a mids closing r s.
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      if opening = closing
      then bb = opening /\ a < s.vs_inst_idx /\ s.vs_inst_idx <= r
      else (bb = opening /\ a < s.vs_inst_idx) \/ MEM bb mids \/
           (bb = closing /\ s.vs_inst_idx <= r)``

Overload dse_restore_cut[local] =
  ``\C fn PG G s h.
    (!v. v IN dse_stale_vars fn PG h \/
         (ctx_has_dalloca C /\
          ?b z. FLOOKUP G v = SOME (b,z) /\ z <> 0 /\ w2n s.vs_fmp < b + z) ==>
         dse_restore_discarded fn s v) /\
    (ctx_has_dalloca C ==>
       !b z. MEM (SOME (b,z)) PG /\ z <> 0 ==> b + z <= w2n s.vs_fmp) /\
    (!opening a mids closing r.
       extend_restore_ok fn.fn_blocks opening a mids closing r /\
       dse_restore_protected fn opening a mids closing r s ==>
       ?root base.
         (EL a opening.bb_instructions).inst_outputs = [root] /\
         lookup_var root s = SOME base /\ w2n s.vs_initial_fmp <= w2n base /\
         w2n base <= w2n s.vs_fmp /\
         (!b z. MEM (SOME (b,z)) PG /\ z <> 0 ==> b + z <= w2n base) /\
         (!v b z. FLOOKUP G v = SOME (b,z) /\ z <> 0 /\ w2n base < b + z /\
                  ~dse_restore_discarded fn s v ==>
                  v IN pointer_derived_vars fn {root}))``

val dse_frame_restore_cuts_statement =
  ``!vs C stk PG G tn fn inst s hs h.
    frame_history vs C stk PG G tn fn inst s hs h ==>
    EVERY inl_restore_discipline C.ctx_functions /\
    o1_ctx_shape_at ShapeO2 C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\ mem_inv raw_mem_ok C vs ==>
    dse_restore_cut C fn PG G s h /\
    LIST_REL (\f h0. dse_restore_cut C f.cf_fn f.cf_params f.cf_prov f.cf_state h0)
      stk hs``

val _ =
  if type_of dse_frame_restore_cuts_statement = bool then ()
  else raise Fail "statement is not a bool"

val dse_restore_discarded_no_read_statement =
  ``dse_restore_discarded fn s v ==>
    (!inst. ALL_DISTINCT (fn_labels fn) /\ active_inst fn inst s ==>
            ~MEM (Var v) inst.inst_operands) /\
    (!i. MEM i (fn_insts fn) /\ i.inst_opcode = PHI ==>
         ~MEM (Var v) i.inst_operands)``

val dse_restore_discarded_advance_statement =
  ``dse_restore_discarded fn s v /\
    RTC (inl_restore_unwritten_edge fn v)
      (s.vs_current_bb,s.vs_inst_idx) (t.vs_current_bb,t.vs_inst_idx) ==>
    dse_restore_discarded fn t v``

val _ =
  if List.all (fn tm => type_of tm = bool)
       [dse_restore_discarded_no_read_statement, dse_restore_discarded_advance_statement]
  then () else raise Fail "statement is not a bool"

Triviality dse_restore_discarded_no_read:
  ^dse_restore_discarded_no_read_statement
Proof
  strip_tac >> conj_tac
  >- (rpt strip_tac >>
      drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
      strip_tac >> fs[inl_restore_redefined_before_use_def] >> metis_tac[]) >>
  metis_tac[inl_restore_window_phi_no_read]
QED

Triviality dse_restore_discarded_advance:
  ^dse_restore_discarded_advance_statement
Proof
  rpt strip_tac >> rpt (goal_assum (drule_at Any)) >>
  metis_tac[RTC_TRANSITIVE, transitive_def]
QED

val dse_stale_step_never_marks_alloca_site_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\ ptr_run_ok F lo C vs /\
    inst.inst_opcode = DALLOCA /\ FLOOKUP G v = SOME (b,z) /\
    (FLOOKUP s.vs_allocas aid = SOME (b,z) \/
     ?f. MEM f stk /\ FLOOKUP f.cf_state.vs_allocas aid = SOME (b,z)) ==>
    (v IN dse_stale_step G stale inst s <=>
     v IN stale /\ ~MEM v inst.inst_outputs)``

val _ =
  if type_of dse_stale_step_never_marks_alloca_site_statement = bool then ()
  else raise Fail "statement is not a bool"

Theorem dse_stale_step_never_marks_alloca_site:
  ^dse_stale_step_never_marks_alloca_site_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac frame_history_erasure >>
  drule_then assume_tac frame_history_active >>
  drule_all_then assume_tac frame_reachable_dalloca >>
  `!stk PG G tn fn j u.
     frame_reachable F vs C stk PG G tn fn j u ==> allocas_below_fmp u` by
    (rpt gen_tac >> strip_tac >>
     drule frame_reachable_decode_stop_fields >> strip_tac >>
     fs[ptr_run_ok_def, allocas_below_fmp_def] >> metis_tac[]) >>
  `EVERY (\f. allocas_below_fmp f.cf_state) stk` by
    metis_tac[frame_reachable_saved_below_fmp] >>
  drule frame_reachable_initial_fmp >> strip_tac >>
  `b + z <= w2n s.vs_initial_fmp` by
    (qpat_x_assum `FLOOKUP s.vs_allocas aid = SOME (b,z) \/ _`
       (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
     >- (res_tac >> fs[allocas_below_fmp_def] >> metis_tac[]) >>
     fs[EVERY_MEM, allocas_below_fmp_def] >> metis_tac[]) >>
  Cases_on `z = 0` >> simp[dse_stale_step_def] >>
  `~(w2n vs.vs_initial_fmp <= b)` by (gvs[] >> decide_tac) >>
  simp[]
QED

Triviality dse_frame_restore_cuts:
  ^dse_frame_restore_cuts_statement
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac
  >- suspend "entry"
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >- suspend "return"
QED

Resume dse_frame_restore_cuts[entry]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `ALL_DISTINCT (fn_labels fn)` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, wf_function_def] >>
  simp[dse_stale_vars_def, dse_stale_observe_def,
       o2PtrProvenanceTheory.frame_prov_observe_def] >>
  rpt gen_tac >> strip_tac >>
  qmatch_asmsub_abbrev_tac `enters_block fn pre s` >>
  `fn_entry_label fn = SOME pre.vs_current_bb` by simp[Abbr `pre`] >>
  drule_all lower_budget_extend_entry_outside >> simp[]
QED

Resume dse_frame_restore_cuts[next]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `EVERY inl_restore_discipline _ /\ _ ==> _` mp_tac >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  drule_then assume_tac frame_history_erasure >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `wf_function fn /\ fn_inst_wf fn /\ inl_restore_discipline fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  mp_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  simp[] >> disch_then (qx_choose_then `bb` strip_assume_tac) >>
  drule_all_then strip_assume_tac step_preserves_control_flow >>
  qabbrev_tac `t = s' with vs_inst_idx := SUC s.vs_inst_idx` >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = SUC s.vs_inst_idx` by
    simp[Abbr `t`] >>
  `!v. dse_restore_discarded fn s v /\ ~MEM v inst.inst_outputs ==>
       dse_restore_discarded fn t v` by
    (gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
     irule dse_restore_discarded_advance >> qexists_tac `s` >> simp[] >>
     irule RTC_SINGLE >>
     simp[inl_restore_unwritten_edge_def] >> metis_tac[]) >>
  qpat_x_assum `dse_restore_cut C fn PG G s h` strip_assume_tac >>
  Cases_on `inst.inst_opcode = SETFMP`
  >- (qpat_assum `inl_restore_discipline fn`
        (qspecl_then [`bb`,`s.vs_inst_idx`] mp_tac o
         REWRITE_RULE [inl_restore_discipline_def]) >>
      impl_tac >-
        (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_MEM]) >>
      disch_then (qx_choosel_then [`opening`,`a`,`mids`,`root`] strip_assume_tac) >>
      mp_tac (BETA_RULE (Q.INST [`b0` |-> `opening`, `bk` |-> `bb`,
        `r` |-> `s.vs_inst_idx`, `i` |-> `inst`]
        lower_budget_extend_cursor_opcodes)) >>
      impl_tac >- simp[] >>
      disch_then (qx_choose_then `w` strip_assume_tac) >>
      `w = root` by metis_tac[CONS_11] >>
      qpat_x_assum `w = root` SUBST_ALL_TAC >>
      qpat_assum `_ ==> inst.inst_opcode = SETFMP /\ _` mp_tac >>
      impl_tac >- simp[] >>
      disch_then (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN ASSUME_TAC)) >>
      qpat_assum `!opening a mids closing r. _ ==> _`
        (qspecl_then [`opening`,`a`,`mids`,`bb`,`s.vs_inst_idx`] mp_tac) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choosel_then [`w`,`restore_base`] strip_assume_tac) >>
      `w = root` by metis_tac[CONS_11] >>
      qpat_x_assum `w = root` SUBST_ALL_TAC >>
      `inst_wf inst` by metis_tac[active_inst_wf] >>
      `inst.inst_outputs = []` by
        (qpat_x_assum `inst_wf inst` mp_tac >> simp[inst_wf_def]) >>
      `s'.vs_fmp = restore_base` by
        (qpat_x_assum `step_inst fuel C inst s = OK s'` mp_tac >>
         simp[venomExecSemanticsTheory.step_inst_non_invoke] >>
         drule_all setfmp_var_execution >> simp[]) >>
      `t.vs_fmp = restore_base` by simp[Abbr `t`] >>
      `step_prov PG G inst s' = G` by simp[step_prov_def, set_prov_def, DRESTRICT_UNIV] >>
      `dse_stale_vars fn PG (h ++ [(inst',t)]) = dse_stale_vars fn PG h` by
        (drule dse_stale_vars_append >> simp[dse_stale_step_def]) >>
      conj_tac
      >- (asm_simp_tac bool_ss [] >> gen_tac >> strip_tac
          >- (`dse_restore_discarded fn s v` by
                (qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
                   (qspec_then `v` mp_tac) >> simp[]) >>
              qpat_assum `!v. dse_restore_discarded fn s v /\ _ ==> _`
                (qspec_then `v` mp_tac) >> simp[]) >>
          Cases_on `dse_restore_discarded fn s v`
          >- (qpat_assum `!v. dse_restore_discarded fn s v /\ _ ==> _`
                (qspec_then `v` mp_tac) >> simp[]) >>
          `v IN pointer_derived_vars fn {root}` by
            (qpat_assum `!v b z. FLOOKUP G v = SOME (b,z) /\ _ ==> _`
               (irule o SPEC_ALL) >> goal_assum (drule_at Any) >> simp[]) >>
          qexistsl_tac [`opening`,`a`,`mids`,`bb`,`s.vs_inst_idx`,`root`] >>
          simp[] >> metis_tac[lookup_block_label, RTC_REFL])
      >> conj_tac >- simp[] >>
      qx_genl_tac [`opening2`,`a2`,`mids2`,`closing2`,`r2`] >>
      disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
      mp_tac (BETA_RULE (Q.INST [`b0` |-> `opening2`, `a` |-> `a2`,
        `mids` |-> `mids2`, `bk` |-> `closing2`, `r` |-> `r2`, `i` |-> `inst`,
        `ctx` |-> `C`, `u` |-> `s'`] lower_budget_extend_next_control)) >>
      impl_tac >- simp[Abbr `t`] >>
      disch_then (mp_tac o #1 o EQ_IMP_RULE o CONJUNCT1) >>
      impl_tac >-
        (qpat_x_assum `?bb. lookup_block s'.vs_current_bb fn.fn_blocks = SOME bb /\ _`
           (qx_choose_then `post_bb` (CONJUNCTS_THEN ASSUME_TAC)) >>
         `post_bb = bb` by
           (qpat_assum `lookup_block s'.vs_current_bb fn.fn_blocks = SOME post_bb` mp_tac >>
            qpat_assum `s'.vs_current_bb = s.vs_current_bb` (once_rewrite_tac o single) >>
            qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
              (once_rewrite_tac o single) >> simp[]) >>
         qpat_x_assum `post_bb = bb` SUBST_ALL_TAC >>
         simp[Abbr `t`] >> first_assum ACCEPT_TAC) >>
      strip_tac >>
      mp_tac (BETA_RULE (Q.INST [`b0` |-> `opening2`, `a` |-> `a2`,
        `mids` |-> `mids2`, `bk` |-> `closing2`, `r` |-> `r2`, `i` |-> `inst`]
        lower_budget_extend_cursor_opcodes)) >>
      impl_tac >- simp[] >> strip_tac >> fs[]) >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `raw_mem_ok C fn inst s` by metis_tac[frame_reachable_mem_inv] >>
  `s'.vs_initial_fmp = s.vs_initial_fmp` by metis_tac[step_inst_initial_fmp] >>
  `step_inst_base inst s = OK s'` by
    metis_tac[venomExecSemanticsTheory.step_inst_non_invoke] >>
  `w2n s.vs_fmp <= w2n s'.vs_fmp` by
    (Cases_on `inst.inst_opcode = DALLOCA`
     >- (irule inl_noninvoke_fmp_step >>
         qexistsl_tac [`C`,`fuel`,`inst`] >>
         fs[pre_fmp_opcode_def, raw_mem_ok_def]) >>
     `inst.inst_opcode <> DRET` by
       (strip_tac >> fs[venomInstTheory.is_terminator_def]) >>
     metis_tac[step_inst_base_OK_fmp_frame, LESS_EQ_REFL]) >>
  `!v. dse_restore_discarded fn s v ==> ~MEM (Var v) inst.inst_operands` by
    (rpt gen_tac >> disch_tac >> drule dse_restore_discarded_no_read >> simp[]) >>
  `dse_stale_vars fn PG (h ++ [(inst',t)]) =
   dse_stale_step G (dse_stale_vars fn PG h) inst s` by
    (drule dse_stale_vars_append >> simp[]) >>
  `!v. v IN dse_stale_vars fn PG (h ++ [(inst',t)]) ==>
       dse_restore_discarded fn t v` by
    (Cases_on `inst.inst_opcode = DALLOCA`
     >- (`ctx_has_dalloca C` by
           (simp[ctx_has_dalloca_def, EXISTS_MEM] >> metis_tac[]) >>
         simp[dse_stale_step_def] >>
         gen_tac >> strip_tac >>
         qpat_assum `!v. dse_restore_discarded fn s v /\ _ ==> _`
           (qspec_then `v` mp_tac) >>
         impl_tac >-
           (qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
              (qspec_then `v` mp_tac) >>
            simp[] >> metis_tac[]) >>
         simp[])
     >> `!v. v IN dse_stale_vars fn PG h ==> ~MEM (Var v) inst.inst_operands` by
          (gen_tac >> disch_tac >>
           `dse_restore_discarded fn s v` suffices_by
             (qpat_assum `!v. dse_restore_discarded fn s v ==> ~MEM (Var v) _`
                (qspec_then `v` MATCH_ACCEPT_TAC)) >>
           qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
             (qspec_then `v` mp_tac) >> simp[]) >>
     drule_all_then assume_tac dse_stale_step_clear >>
     simp[] >> gen_tac >> strip_tac >>
     qpat_assum `!v. dse_restore_discarded fn s v /\ _ ==> _` (qspec_then `v` mp_tac) >>
     impl_tac >-
       (qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
          (qspec_then `v` mp_tac) >> simp[]) >>
     simp[]) >>
  `ctx_has_dalloca C ==> allocas_below_fmp s'` by
    (disch_tac >>
     `ptr_run_ok F lo C vs` by
       (fs[ptr_discipline_of_run_ok, ptr_run_ok_def] >>
        metis_tac[]) >>
     `!stk PG G tn fn inst u. frame_reachable F vs C stk PG G tn fn inst u ==>
         allocas_below_fmp u` by
       (rpt gen_tac >> strip_tac >>
        qpat_assum `frame_reachable F vs C stk' PG' G' tn' fn' inst'' u`
          (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_decode_stop_fields)) >>
        fs[ptr_run_ok_def, allocas_below_fmp_def] >> metis_tac[]) >>
     `frame_reachable F vs C stk PG (step_prov PG G inst s')
        (step_taint inst s s' tn) fn inst' t` by
       (qunabbrev_tac `t` >>
        irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_next)) >>
        metis_tac[]) >>
     `allocas_below_fmp t` by
       (qpat_assum `!stk PG G tn fn inst u. _ ==> allocas_below_fmp u`
           (irule o SPEC_ALL) >> goal_assum (drule_at Any)) >>
     qpat_x_assum `allocas_below_fmp t` mp_tac >>
     simp[allocas_below_fmp_def, Abbr `t`] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `!v b z. FLOOKUP (step_prov PG G inst s') v = SOME (b,z) ==>
     (~MEM v inst.inst_outputs /\ FLOOKUP G v = SOME (b,z)) \/
     (inst.inst_outputs = [v] /\
      ((inst.inst_opcode = DALLOCA /\ (z <> 0 ==> b + z <= w2n s'.vs_fmp)) \/
       (inst.inst_opcode = ALLOCA /\ FLOOKUP s'.vs_allocas inst.inst_id = SOME (b,z)) \/
       (inst.inst_opcode = PARAM /\ MEM (SOME (b,z)) PG) \/
       ((inst.inst_opcode = ADD \/ inst.inst_opcode = SUB \/ inst.inst_opcode = ASSIGN) /\
        ?u. MEM (Var u) inst.inst_operands /\ FLOOKUP G u = SOME (b,z))))` by
    (rpt gen_tac >> simp[step_prov_def] >> disch_tac >>
     Cases_on `MEM v inst.inst_outputs`
     >- (`inst.inst_outputs = [v] /\ out_prov PG G inst s' = SOME (b,z)` by
           (qpat_x_assum `FLOOKUP (set_prov G _ _) v = SOME (b,z)` mp_tac >>
            Cases_on `inst.inst_outputs` >> fs[] >>
            rename1 `inst.inst_outputs = out::outs` >>
            Cases_on `outs` >>
            Cases_on `out_prov PG G inst s'` >>
            fs[set_prov_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE]) >>
         qpat_x_assum `out_prov PG G inst s' = SOME (b,z)` mp_tac >>
         simp[out_prov_def] >>
         Cases_on `inst.inst_opcode = ALLOCA` >> simp[] >>
         Cases_on `inst.inst_opcode = DALLOCA`
         >- (Cases_on `lookup_var v s'` >> simp[] >> decide_tac) >>
         Cases_on `inst.inst_opcode = PARAM`
         >- (Cases_on `inst.inst_operands` >> simp[] >>
             rename1 `inst.inst_operands = op::ops` >> Cases_on `ops` >> simp[] >>
             Cases_on `op` >> simp[] >>
             metis_tac[EL_MEM]) >>
         Cases_on `inst.inst_opcode = ADD \/ inst.inst_opcode = SUB \/
                   inst.inst_opcode = ASSIGN` >> simp[] >>
         metis_tac[first_prov_source]) >>
     simp[] >> fs[set_prov_non_output]) >>
  `!v b z. ctx_has_dalloca C /\
     FLOOKUP (step_prov PG G inst s') v = SOME (b,z) /\
     z <> 0 /\ w2n s'.vs_fmp < b + z ==> dse_restore_discarded fn t v` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!v b z. FLOOKUP (step_prov PG G inst s') v = SOME (b,z) ==> _`
       (qspecl_then [`v`,`b`,`z`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac
     >- (qpat_assum `!v. dse_restore_discarded fn s v /\ _ ==> _`
           (qspec_then `v` MATCH_MP_TAC) >>
         reverse conj_tac >- first_assum ACCEPT_TAC >>
         qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
           (qspec_then `v` MATCH_MP_TAC) >>
         disj2_tac >> simp[] >> qexistsl_tac [`b`,`z`] >> simp[] >> decide_tac)
     >- (qpat_x_assum `z <> 0 ==> _` mp_tac >> simp[] >> decide_tac)
     >- (`b + z <= w2n s'.vs_initial_fmp` by
           metis_tac[allocas_below_fmp_def] >>
         `w2n s'.vs_initial_fmp <= w2n s.vs_fmp` by
           (qpat_assum `s'.vs_initial_fmp = s.vs_initial_fmp` (once_rewrite_tac o single) >>
            qpat_assum `raw_mem_ok C fn inst s`
              (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
               REWRITE_RULE [raw_mem_ok_def])) >>
         CCONTR_TAC >> decide_tac)
     >- (`b + z <= w2n s.vs_fmp` by metis_tac[] >> CCONTR_TAC >> decide_tac) >>
     rename1 `MEM (Var u) inst.inst_operands` >>
     `dse_restore_discarded fn s u` suffices_by
       (qpat_assum `!v. dse_restore_discarded fn s v ==> ~MEM (Var v) _`
          (qspec_then `u` mp_tac) >> simp[]) >>
     qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
       (qspec_then `u` MATCH_MP_TAC) >>
     disj2_tac >> simp[] >> qexistsl_tac [`b`,`z`] >> simp[] >> decide_tac) >>
  conj_tac
  >- (gen_tac >> strip_tac
      >- (qpat_assum `!v. v IN dse_stale_vars fn PG (h ++ [(inst',t)]) ==> _`
            (qspec_then `v` mp_tac) >>
          impl_tac >- first_assum ACCEPT_TAC >>
          simp_tac (srw_ss()) [Abbr `t`] >> disch_then ACCEPT_TAC) >>
      qpat_assum `!v b z. ctx_has_dalloca C /\ FLOOKUP (step_prov PG G inst s') _ = _ /\ _ ==> _`
        (qspecl_then [`v`,`b`,`z`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp_tac (srw_ss()) [Abbr `t`] >> disch_then ACCEPT_TAC) >>
  conj_tac
  >- (rpt strip_tac >>
      `b + z <= w2n s.vs_fmp` by metis_tac[] >>
      simp[Abbr `t`] >> decide_tac) >>
  qx_genl_tac [`opening`,`a`,`mids`,`closing`,`r`] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `opening`, `bk` |-> `closing`, `i` |-> `inst`,
    `ctx` |-> `C`, `u` |-> `s'`] lower_budget_extend_next_control)) >>
  impl_tac >- simp[Abbr `t`] >>
  disch_then (CONJUNCTS_THEN2 (mp_tac o #1 o EQ_IMP_RULE) ASSUME_TAC) >>
  impl_tac >-
    (qpat_assum `?bb. lookup_block s'.vs_current_bb fn.fn_blocks = SOME bb /\ _` mp_tac >>
     qunabbrev_tac `t` >> simp_tac (srw_ss()) [] >> disch_then ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN (CONJUNCTS_THEN ASSUME_TAC))
  >- (mp_tac (BETA_RULE (Q.INST [`b0` |-> `opening`, `bk` |-> `closing`, `i` |-> `inst`]
        lower_budget_extend_cursor_opcodes)) >>
      impl_tac >- simp[] >>
      disch_then (qx_choose_then `root`
        (CONJUNCTS_THEN2 ASSUME_TAC (mp_tac o CONJUNCT1))) >>
      impl_tac >- simp[] >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
      `ctx_has_dalloca C` by metis_tac[frame_reachable_dalloca] >>
      `lookup_var root t = SOME s.vs_fmp` by
        (simp[lookup_var_def, Abbr `t`] >>
         drule_all extend_base_dalloca_binding >> simp[lookup_var_def]) >>
      qexistsl_tac [`root`,`s.vs_fmp`] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >-
        (simp[Abbr `t`] >>
         qpat_assum `raw_mem_ok C fn inst s`
           (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
            REWRITE_RULE [raw_mem_ok_def])) >>
      conj_tac >- simp[Abbr `t`] >>
      conj_tac >-
        (qpat_assum `ctx_has_dalloca C ==> !b z. MEM (SOME (b,z)) PG /\ _ ==> _` MATCH_MP_TAC >>
         first_assum ACCEPT_TAC) >>
      qx_genl_tac [`v`,`b`,`z`] >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
      Cases_on `MEM v inst.inst_outputs`
      >- (`v = root` by
            (qpat_assum `MEM v inst.inst_outputs` mp_tac >>
             qpat_assum `inst.inst_outputs = [root]` (once_rewrite_tac o single) >>
             simp_tac (srw_ss()) []) >>
          qpat_x_assum `v = root` SUBST_ALL_TAC >>
          irule roots_in_pointer_derived_vars >> simp[]) >>
      `FLOOKUP G v = SOME (b,z)` by
        metis_tac[step_prov_def, set_prov_non_output] >>
      `dse_restore_discarded fn t v` suffices_by
        (qunabbrev_tac `t` >>
         qpat_assum `!b0 a m c r w. (EL a b0.bb_instructions).inst_outputs = [w] ==> _` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
      qpat_assum `!v. dse_restore_discarded fn s v /\ _ ==> _`
        (qspec_then `v` MATCH_MP_TAC) >>
      simp[] >>
      qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
        (qspec_then `v` MATCH_MP_TAC) >>
      disj2_tac >> simp[] >> qexistsl_tac [`b`,`z`] >> simp[]) >>
  qpat_assum `!opening a mids closing r. _ ==> _`
    (qspecl_then [`opening`,`a`,`mids`,`closing`,`r`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`root`,`restore_base`] strip_assume_tac) >>
  qpat_assum `!v. (EL a opening.bb_instructions).inst_outputs = [v] /\ _ ==> _`
    (qspec_then `root` mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qexistsl_tac [`root`,`restore_base`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[] >>
  conj_tac >- simp[Abbr `t`] >>
  conj_tac >- (simp[Abbr `t`] >> decide_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qx_genl_tac [`v`,`b`,`z`] >> strip_tac >>
  `~dse_restore_discarded fn t v` by
    (qunabbrev_tac `t` >>
     qpat_assum `!b0 a m c r w. (EL a b0.bb_instructions).inst_outputs = [w] ==> _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
  qpat_assum `!v b z. FLOOKUP (step_prov PG G inst s') v = SOME (b,z) ==> _`
    (qspecl_then [`v`,`b`,`z`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac
  >- (`~dse_restore_discarded fn s v` by
        (qpat_assum `~dse_restore_discarded fn t v` mp_tac >>
         qpat_assum `~MEM v inst.inst_outputs` mp_tac >>
         qpat_assum `!v. dse_restore_discarded fn s v /\ _ ==> _`
           (qspec_then `v` mp_tac) >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
      qpat_assum `!v b z. FLOOKUP G v = SOME (b,z) /\ _ ==> _`
        (qspecl_then [`v`,`b`,`z`] MATCH_MP_TAC) >>
      rpt conj_tac >> first_assum ACCEPT_TAC)
  >- fs[]
  >- (`ctx_has_dalloca C` by
        (qpat_assum `extend_restore_ok fn.fn_blocks opening a mids closing r` mp_tac >>
         simp_tac (srw_ss()) [Once extend_restore_ok_def, LET_THM] >> strip_tac >>
         `MEM (EL a opening.bb_instructions) (fn_insts fn)` by
           (simp[fn_insts_def] >> irule venomFnInstsProofsTheory.mem_fn_insts_blocks >>
            qexists_tac `opening` >> simp[EL_MEM]) >>
         simp[ctx_has_dalloca_def, EXISTS_MEM] >>
         qexists_tac `fn` >> simp[] >>
         qexists_tac `EL a opening.bb_instructions` >> simp[]) >>
      `b + z <= w2n s'.vs_initial_fmp` by metis_tac[allocas_below_fmp_def] >>
      `w2n s'.vs_initial_fmp <= w2n restore_base` by
        (qpat_assum `s'.vs_initial_fmp = s.vs_initial_fmp` (once_rewrite_tac o single) >>
         first_assum ACCEPT_TAC) >>
      CCONTR_TAC >> decide_tac)
  >- (`b + z <= w2n restore_base` by metis_tac[] >> CCONTR_TAC >> decide_tac) >>
  rename1 `MEM (Var u) inst.inst_operands` >>
  `~dse_restore_discarded fn s u` by
    (qpat_assum `MEM (Var u) inst.inst_operands` mp_tac >>
     qpat_assum `!v. dse_restore_discarded fn s v ==> ~MEM (Var v) _`
       (qspec_then `u` mp_tac) >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `u IN pointer_derived_vars fn {root}` by
    (qpat_assum `!v b z. FLOOKUP G v = SOME (b,z) /\ _ ==> _`
       (qspecl_then [`u`,`b`,`z`] MATCH_MP_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  irule pointer_derived_vars_edge >> simp[] >>
  qexistsl_tac [`inst`,`u`] >> simp[is_pointer_preserving_op_def]
QED

Resume dse_frame_restore_cuts[block]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `enters_block fn s' s1` >>
  qpat_x_assum `EVERY inl_restore_discipline _ /\ _ ==> _` mp_tac >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  drule_then assume_tac frame_history_erasure >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `wf_function fn /\ fn_inst_wf fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  mp_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `bb` strip_assume_tac) >>
  `MEM inst.inst_opcode [JMP; JNZ; DJMP]` by
    (drule_all step_inst_ok_terminator_jump >> simp[]) >>
  `inst.inst_outputs = []` by metis_tac[terminator_no_outputs, active_inst_wf] >>
  `MEM s'.vs_current_bb (extend_window_targets inst)` by metis_tac[extend_step_target] >>
  `s'.vs_fmp = s.vs_fmp /\ s'.vs_vars = s.vs_vars` by
    (qpat_assum `step_inst fuel C inst s = OK s'` mp_tac >>
     qpat_assum `MEM inst.inst_opcode [JMP; JNZ; DJMP]` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp_tac (srw_ss()) [] >> strip_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs(), jump_to_def] >>
     rw[] >> gvs[jump_to_def] >> pairarg_tac >> gvs[jump_to_def]) >>
  qpat_assum `enters_block fn s' s1`
    (mp_tac o REWRITE_RULE [enters_block_def]) >>
  Cases_on `lookup_block s'.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block s'.vs_current_bb fn.fn_blocks = SOME dest` >>
  disch_then (qx_choose_then `phi_post` strip_assume_tac) >>
  drule_then assume_tac eval_phis_only_updates_vs_vars >>
  `s1.vs_current_bb = s'.vs_current_bb /\
   s1.vs_inst_idx = phi_prefix_length dest.bb_instructions /\
   s1.vs_prev_bb = s'.vs_prev_bb /\
   s1.vs_fmp = s.vs_fmp /\ s1.vs_initial_fmp = s.vs_initial_fmp` by
    (qpat_assum `s1 = phi_post with vs_inst_idx := _` (once_rewrite_tac o single) >>
     qpat_assum `phi_post = s' with vs_vars := _` (once_rewrite_tac o single) >>
     simp[] >> metis_tac[step_inst_initial_fmp]) >>
  `MEM dest fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed dest` by metis_tac[wf_function_def] >>
  `s1.vs_inst_idx < LENGTH dest.bb_instructions` by
    (mp_tac (Q.INST [`s` |-> `s1`, `inst` |-> `inst'`]
        lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
     impl_tac >- simp[] >>
     simp_tac (srw_ss()) [get_instruction_def, AllCaseEqs()] >> strip_tac >>
     `bb' = dest` by metis_tac[optionTheory.SOME_11] >> fs[]) >>
  `!v. dse_restore_discarded fn s v /\ v NOTIN origin_phi_writes dest.bb_instructions ==>
       dse_restore_discarded fn s1 v` by
    (gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
     irule dse_restore_discarded_advance >> qexists_tac `s` >>
     conj_tac >- first_assum ACCEPT_TAC >>
     irule (REWRITE_RULE [transitive_def] RTC_TRANSITIVE) >>
     qexists_tac `(s'.vs_current_bb,0)` >>
     conj_tac
     >- (irule RTC_SINGLE >> simp[inl_restore_unwritten_edge_def] >>
         metis_tac[]) >>
     qpat_assum `s1.vs_current_bb = s'.vs_current_bb` (once_rewrite_tac o single) >>
     qpat_assum `s1.vs_inst_idx = phi_prefix_length dest.bb_instructions`
       (once_rewrite_tac o single) >>
     irule inl_boundary_unwritten_phi_prefix >> simp[]) >>
  `!i v. MEM i dest.bb_instructions /\ i.inst_opcode = PHI /\
          dse_restore_discarded fn s v ==> ~MEM (Var v) i.inst_operands` by
    (rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
     `MEM i (fn_insts fn)` by
       (simp[fn_insts_def] >> irule venomFnInstsProofsTheory.mem_fn_insts_blocks >>
        qexists_tac `dest` >> simp[]) >>
     qpat_assum `dse_restore_discarded fn s v`
       (irule o CONJUNCT2 o MATCH_MP dse_restore_discarded_no_read) >>
     simp[]) >>
  qpat_x_assum `dse_restore_cut C fn PG G s h` strip_assume_tac >>
  `dse_stale_vars fn PG (h ++ [(inst',s1)]) =
   dse_stale_vars fn PG h DIFF origin_phi_writes dest.bb_instructions` by
    (drule dse_stale_vars_append >> simp[] >> strip_tac >>
     irule dse_stale_phis_clear >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!i v. MEM i dest.bb_instructions /\ _ /\ _ ==> _`
       (qspecl_then [`i`,`v`] MATCH_MP_TAC) >>
     simp[] >>
     qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
       (qspec_then `v` MATCH_MP_TAC) >> simp[]) >>
  `!is v site. FLOOKUP (phis_prov s'.vs_prev_bb G is) v = SOME site ==>
     (v NOTIN origin_phi_writes is /\ FLOOKUP G v = SOME site) \/
     ?i u. MEM i is /\ i.inst_opcode = PHI /\ MEM (Var u) i.inst_operands /\
           MEM v i.inst_outputs /\ FLOOKUP G u = SOME site` by
    (Induct >> simp[phis_prov_def, origin_phi_writes_def] >>
     qx_gen_tac `i` >> Cases_on `i.inst_opcode = PHI` >> simp[] >>
     rpt gen_tac >> Cases_on `MEM v i.inst_outputs` >>
     simp[FLOOKUP_set_prov]
     >- (Cases_on `i.inst_outputs = [v]` >> simp[] >>
         disch_tac >>
         qexists_tac `i` >> simp[] >>
         qpat_x_assum `phi_prov s'.vs_prev_bb G i = SOME site` mp_tac >>
         Cases_on `s'.vs_prev_bb` >> simp[phi_prov_def] >>
         rename1 `resolve_phi lbl i.inst_operands` >>
         Cases_on `resolve_phi lbl i.inst_operands` >> simp[] >>
         rename1 `resolve_phi lbl i.inst_operands = SOME op` >>
         Cases_on `op` >> simp[op_prov_def] >> metis_tac[resolve_phi_MEM_el]) >>
     metis_tac[MEM]) >>
  `!v site. FLOOKUP (entry_prov fn s' G) v = SOME site ==>
     (v NOTIN origin_phi_writes dest.bb_instructions /\ FLOOKUP G v = SOME site) \/
     ?i u. MEM i dest.bb_instructions /\ i.inst_opcode = PHI /\
           MEM (Var u) i.inst_operands /\ MEM v i.inst_outputs /\ FLOOKUP G u = SOME site` by
    (simp[entry_prov_def] >> metis_tac[]) >>
  conj_tac
  >- (qpat_assum `dse_stale_vars fn PG (h ++ [(inst',s1)]) = _`
        (once_rewrite_tac o single) >>
      simp_tac (srw_ss()) [] >> gen_tac >> strip_tac
      >- (qpat_assum `!v. dse_restore_discarded fn s v /\ _ ==> _`
            (qspec_then `v` MATCH_MP_TAC) >>
          reverse conj_tac >- first_assum ACCEPT_TAC >>
          qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
            (qspec_then `v` MATCH_MP_TAC) >> simp[]) >>
      qpat_assum `!v site. FLOOKUP (entry_prov fn s' G) v = SOME site ==> _`
        (qspecl_then [`v`,`(b,z)`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      strip_tac
      >- (qpat_assum `!v. dse_restore_discarded fn s v /\ _ ==> _`
            (qspec_then `v` MATCH_MP_TAC) >>
          reverse conj_tac >- first_assum ACCEPT_TAC >>
          qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
            (qspec_then `v` MATCH_MP_TAC) >> disj2_tac >> simp[] >> metis_tac[]) >>
      rename1 `MEM (Var u) i.inst_operands` >>
      `dse_restore_discarded fn s u` suffices_by
        (qpat_assum `!i v. MEM i dest.bb_instructions /\ _ /\ _ ==> _`
           (qspecl_then [`i`,`u`] mp_tac) >>
         qpat_assum `MEM (Var u) i.inst_operands` (fn th => REWRITE_TAC[th]) >>
         metis_tac[]) >>
      qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
        (qspec_then `u` MATCH_MP_TAC) >> disj2_tac >> simp[] >> metis_tac[]) >>
  conj_tac >- (qpat_assum `ctx_has_dalloca C ==> _` mp_tac >> simp_tac (srw_ss()) [] >>
                qpat_assum `s1.vs_fmp = s.vs_fmp` (once_rewrite_tac o single) >>
                disch_then ACCEPT_TAC) >>
  qx_genl_tac [`opening`,`a`,`mids`,`closing`,`r`] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `opening`, `bk` |-> `closing`, `i` |-> `inst`,
    `ctx` |-> `C`, `u` |-> `s'`, `t` |-> `s1`] lower_budget_extend_block_control)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 (mp_tac o #2 o EQ_IMP_RULE) ASSUME_TAC) >>
  impl_tac >-
    (qpat_assum `?bb. lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\ _` mp_tac >>
     simp_tac (srw_ss()) [] >> disch_then ACCEPT_TAC) >>
  disch_tac >>
  `s1.vs_vars = s.vs_vars` by
    (qpat_assum `_ ==> s1.vs_vars = s'.vs_vars /\ _` mp_tac >>
     impl_tac >-
       (qpat_assum `?bb. lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\ _` mp_tac >>
        simp_tac (srw_ss()) [] >> disch_then ACCEPT_TAC) >>
     strip_tac >> metis_tac[]) >>
  qpat_assum `!opening a mids closing r. _ ==> _`
    (qspecl_then [`opening`,`a`,`mids`,`closing`,`r`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`root`,`restore_base`] strip_assume_tac) >>
  qexistsl_tac [`root`,`restore_base`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- fs[lookup_var_def] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qx_genl_tac [`v`,`b`,`z`] >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `!v site. FLOOKUP (entry_prov fn s' G) v = SOME site ==> _`
    (qspecl_then [`v`,`(b,z)`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac
  >- (`~dse_restore_discarded fn s v` by
        (qpat_assum `!b0 a m c r w. (EL a b0.bb_instructions).inst_outputs = [w] ==> _` mp_tac >>
         qpat_assum `v NOTIN origin_phi_writes dest.bb_instructions` mp_tac >>
         qpat_assum `!v. dse_restore_discarded fn s v /\ _ ==> _`
           (qspec_then `v` mp_tac) >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
      qpat_assum `!v b z. FLOOKUP G v = SOME (b,z) /\ _ ==> _`
        (qspecl_then [`v`,`b`,`z`] MATCH_MP_TAC) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rename1 `MEM (Var u) i.inst_operands` >>
  `~dse_restore_discarded fn s u` by
    (qpat_assum `MEM (Var u) i.inst_operands` mp_tac >>
     qpat_assum `!i v. MEM i dest.bb_instructions /\ _ /\ _ ==> _`
       (qspecl_then [`i`,`u`] mp_tac) >>
     qpat_assum `MEM i dest.bb_instructions` mp_tac >>
     qpat_assum `i.inst_opcode = PHI` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `u IN pointer_derived_vars fn {root}` by
    (qpat_assum `!v b z. FLOOKUP G v = SOME (b,z) /\ _ ==> _`
       (qspecl_then [`u`,`b`,`z`] MATCH_MP_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `MEM i (fn_insts fn)` by
    (simp[fn_insts_def] >> irule venomFnInstsProofsTheory.mem_fn_insts_blocks >>
     qexists_tac `dest` >> simp[]) >>
  irule pointer_derived_vars_edge >> simp[] >>
  qexistsl_tac [`i`,`u`] >> simp[is_pointer_preserving_op_def]
QED

Resume dse_frame_restore_cuts[call]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `EVERY inl_restore_discipline _ /\ _ ==> _` mp_tac >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  reverse conj_tac >-
    (qpat_assum `dse_restore_cut C fn PG G s h` mp_tac >>
     qpat_assum `LIST_REL _ stk hs` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp_tac (srw_ss()) [] >>
     strip_tac >> strip_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  drule_then assume_tac frame_history_erasure >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `MEM fn' C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels fn')` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, wf_function_def] >>
  `fn_entry_label fn' = SOME cs.vs_current_bb /\ cs.vs_fmp = s.vs_fmp` by
    (qpat_assum `setup_callee fn' args s = SOME cs` mp_tac >>
     simp_tac (srw_ss()) [setup_callee_def, fn_entry_label_def, entry_block_def, AllCaseEqs()] >>
     strip_tac >> gvs[]) >>
  `s''.vs_fmp = s.vs_fmp` by
    (qpat_assum `enters_block fn' cs s''` mp_tac >>
     simp_tac (srw_ss()) [enters_block_def, AllCaseEqs()] >>
     strip_tac >> drule eval_phis_only_updates_vs_vars >> disch_tac >>
     simp[] >>
     qpat_assum `_ = cs with vs_vars := _` (once_rewrite_tac o single) >> simp[]) >>
  qpat_x_assum `dse_restore_cut C fn PG G s h` strip_assume_tac >>
  simp[dse_stale_vars_def, dse_stale_observe_def,
       o2PtrProvenanceTheory.frame_prov_observe_def] >>
  conj_tac
  >- (strip_tac >> qx_genl_tac [`b`,`z`] >> simp[MEM_MAP] >> strip_tac >>
      rename1 `MEM op ops` >>
      `MEM op inst.inst_operands` by
        (qpat_assum `decode_invoke inst = SOME (nm,ops)` mp_tac >>
         simp_tac (srw_ss()) [decode_invoke_def, AllCaseEqs()] >>
         strip_tac >> simp[]) >>
      Cases_on `op` >> fs[op_prov_def] >>
      rename1 `SOME (b,z) = FLOOKUP G v` >>
      CCONTR_TAC >>
      `dse_restore_discarded fn s v` suffices_by
        (disch_then (mp_tac o CONJUNCT1 o MATCH_MP dse_restore_discarded_no_read) >>
         disch_then (qspec_then `inst` mp_tac) >> simp[]) >>
      qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
        (qspec_then `v` MATCH_MP_TAC) >>
      disj2_tac >> qexistsl_tac [`b`,`z`] >> simp[Once EQ_SYM_EQ] >> decide_tac) >>
  qx_genl_tac [`opening`,`a`,`mids`,`closing`,`r`] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn'`, `b0` |-> `opening`, `bk` |-> `closing`,
    `s` |-> `cs`, `t` |-> `s''`] lower_budget_extend_entry_outside)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `?bb. lookup_block s''.vs_current_bb fn'.fn_blocks = SOME bb /\ _` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp_tac (srw_ss()) [] >> metis_tac[]
QED

Resume dse_frame_restore_cuts[return]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `EVERY inl_restore_discipline _ /\ _ ==> _` mp_tac >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC o BETA_RULE o PURE_REWRITE_RULE [LIST_REL_def])) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qabbrev_tac `t = s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx` >>
  drule_then assume_tac frame_history_erasure >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  drule frame_history_local_structure_stack >> simp[] >> strip_tac >>
  `ALL_DISTINCT (fn_labels f.cf_fn)` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, wf_function_def] >>
  `?ptrs. EVERY (o2_ptr_ok ptrs) C.ctx_functions` by
    (qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[ptr_discipline_of_run_ok, EVERY_MEM] >>
     metis_tac[]) >>
  `inst.inst_opcode = RET` by
    (`o2_ptr_ok ptrs fn` by fs[EVERY_MEM] >>
     `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
     drule step_inst_intret_opcodes >> simp[] >>
     qpat_assum `o2_ptr_ok ptrs fn` mp_tac >>
     simp_tac (srw_ss()) [o2_ptr_ok_def] >>
     disch_then (mp_tac o CONJUNCT1 o CONJUNCT2) >>
     disch_then (qspec_then `inst` mp_tac) >> simp[] >>
     POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >> strip_tac >> gvs[]) >>
  drule_all_then strip_assume_tac frame_callee_fmp_floor >>
  drule_all_then strip_assume_tac ret_merge_callee_fmp_floor >>
  drule_then assume_tac return_binding_current_bb >>
  `t.vs_current_bb = f.cf_state.vs_current_bb /\
   t.vs_inst_idx = SUC f.cf_state.vs_inst_idx /\ t.vs_fmp = f.cf_state.vs_fmp` by
    simp[Abbr `t`] >>
  `dse_stale_vars f.cf_fn f.cf_params (caller_h ++ [(inst',t)]) =
   dse_stale_vars f.cf_fn f.cf_params caller_h DIFF set f.cf_inst.inst_outputs` by
    (irule dse_stale_vars_resume >> metis_tac[]) >>
  drule_all_then strip_assume_tac active_inst_block_lookup >>
  `!v. ~MEM v f.cf_inst.inst_outputs /\ dse_restore_discarded f.cf_fn f.cf_state v ==>
       dse_restore_discarded f.cf_fn t v` by
    (gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
     irule dse_restore_discarded_advance >> qexists_tac `f.cf_state` >>
     conj_tac >- first_assum ACCEPT_TAC >> simp[] >>
     irule RTC_SINGLE >> simp[inl_restore_unwritten_edge_def, is_terminator_def] >>
     metis_tac[]) >>
  qpat_x_assum `dse_restore_cut C f.cf_fn f.cf_params f.cf_prov f.cf_state caller_h`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  conj_tac
  >- (qpat_assum `dse_stale_vars f.cf_fn f.cf_params (caller_h ++ [(inst',t)]) = _`
        (once_rewrite_tac o single) >>
      simp_tac (srw_ss()) [FLOOKUP_DRESTRICT] >> gen_tac >> strip_tac
      >- (qpat_assum `!v. ~MEM v f.cf_inst.inst_outputs /\ _ ==> _`
            (qspec_then `v` MATCH_MP_TAC) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          qpat_assum `!v. v IN dse_stale_vars f.cf_fn f.cf_params caller_h \/ _ ==> _`
            (qspec_then `v` MATCH_MP_TAC) >> simp[]) >>
      qpat_assum `!v. ~MEM v f.cf_inst.inst_outputs /\ _ ==> _`
        (qspec_then `v` MATCH_MP_TAC) >>
      conj_tac >- metis_tac[optionTheory.NOT_NONE_SOME] >>
      qpat_assum `!v. v IN dse_stale_vars f.cf_fn f.cf_params caller_h \/ _ ==> _`
        (qspec_then `v` MATCH_MP_TAC) >>
      disj2_tac >> simp[] >>
      qpat_assum `t.vs_fmp = f.cf_state.vs_fmp` (once_rewrite_tac o single o SYM) >>
      first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `ctx_has_dalloca C ==> !b z. MEM (SOME (b,z)) f.cf_params /\ _ ==> _`
       mp_tac >> simp_tac (srw_ss()) [] >>
     qpat_assum `t.vs_fmp = f.cf_state.vs_fmp` (once_rewrite_tac o single) >>
     disch_then ACCEPT_TAC) >>
  qx_genl_tac [`opening`,`a`,`mids`,`closing`,`r`] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`fn` |-> `f.cf_fn`, `b0` |-> `opening`,
    `bk` |-> `closing`, `call_inst` |-> `f.cf_inst`, `s` |-> `f.cf_state`]
    lower_budget_extend_call_resume_outside)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `?bb. lookup_block t.vs_current_bb f.cf_fn.fn_blocks = SOME bb /\ _` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp_tac (srw_ss()) [] >> metis_tac[]
QED

Finalise dse_frame_restore_cuts[local]

Theorem o2_stale_run_ok_from_restore:
  ^o2_stale_run_ok_from_restore_statement
Proof
  strip_tac >> simp[o2_stale_run_ok_def] >> rpt gen_tac >> strip_tac >>
  drule_then assume_tac frame_history_active >>
  drule_then assume_tac frame_history_erasure >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `ALL_DISTINCT (fn_labels fn)` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, wf_function_def] >>
  drule_all dse_frame_restore_cuts >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `!v. v IN dse_stale_vars fn PG h ==> ~MEM (Var v) inst.inst_operands` by
    (gen_tac >> strip_tac >>
     `dse_restore_discarded fn s v` suffices_by
       (disch_then (mp_tac o CONJUNCT1 o MATCH_MP dse_restore_discarded_no_read) >>
        disch_then (qspec_then `inst` mp_tac) >> simp[]) >>
     qpat_assum `!v. v IN dse_stale_vars fn PG h \/ _ ==> _`
       (qspec_then `v` MATCH_MP_TAC) >> simp[]) >>
  simp[dse_stale_access_ok_def] >> conj_tac >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
  >- (mp_tac (Q.INST [`ops` |-> `ops`, `inst` |-> `inst`]
        ld_descriptor_offset_operand) >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`ops` |-> `ops`, `inst` |-> `inst`]
    ld_descriptor_offset_operand) >> simp[] >> metis_tac[]
QED

Theorem o2_setfmp_run_ok_from_restore:
  EVERY inl_restore_discipline C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  ptr_discipline_of F o2_ptr_ok lo C vs /\ mem_inv raw_mem_ok C vs ==>
  o2_setfmp_run_ok C vs
Proof
  strip_tac >> simp[o2_setfmp_run_ok_def] >> rpt gen_tac >> strip_tac >>
  rename1 `step_inst fuel C inst s = OK t` >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_then strip_assume_tac frame_reachable_has_history >>
  drule_then assume_tac frame_history_active >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `ALL_DISTINCT (fn_labels fn) /\ fn_inst_wf fn /\ inl_restore_discipline fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, wf_function_def] >>
  drule_all_then (qx_choose_then `bb` strip_assume_tac)
    lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `inst_wf inst` by metis_tac[active_inst_wf] >>
  `inst.inst_outputs = []` by
    (qpat_x_assum `inst_wf inst` mp_tac >> simp[inst_wf_def]) >>
  qpat_assum `inl_restore_discipline fn`
    (qspecl_then [`bb`,`s.vs_inst_idx`] mp_tac o
     REWRITE_RULE [inl_restore_discipline_def]) >>
  impl_tac >- (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_MEM]) >>
  disch_then (qx_choosel_then [`opening`,`a`,`mids`,`root`] strip_assume_tac) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `opening`, `bk` |-> `bb`,
    `r` |-> `s.vs_inst_idx`, `i` |-> `inst`] lower_budget_extend_cursor_opcodes)) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `w` strip_assume_tac) >>
  `w = root` by metis_tac[CONS_11] >>
  qpat_x_assum `w = root` SUBST_ALL_TAC >>
  qpat_assum `_ ==> inst.inst_opcode = SETFMP /\ _` mp_tac >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN ASSUME_TAC)) >>
  drule_all dse_frame_restore_cuts >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `!opening a mids closing r. _ ==> _`
    (qspecl_then [`opening`,`a`,`mids`,`bb`,`s.vs_inst_idx`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`w`,`restore_base`] strip_assume_tac) >>
  `w = root` by metis_tac[CONS_11] >>
  qpat_x_assum `w = root` SUBST_ALL_TAC >>
  qpat_x_assum `step_inst fuel C inst s = OK t` mp_tac >>
  simp[venomExecSemanticsTheory.step_inst_non_invoke] >>
  drule_all setfmp_var_execution >> simp[]
QED
