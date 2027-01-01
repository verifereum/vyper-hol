Theory concretizePtrHistoryCoverage
Ancestors
  concretizePtrContextRoot concretizePtrChronologicalHistory
  concretizePtrPairedRoot concretizePtrForwardingTransport
  concretizePtrOperationalOpcodes venomWf unitLabelMapIdentity
  concretizePtrPairedPrefix concretizePtrStructuralTranscript
  concretizePtrStructuralTrace concretizeDecodeSuffix contextCodegenRel venomExecSemantics
  venomState venomInst venomInstProps venomExecProofs stepWriteFootprintForward
  memSafeRun list rich_list finite_map arithmetic

Theorem ptr_paired_history_forwarding_transport:
  EVERY fn_inst_wf C.ctx_functions /\
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  a.po_inst.inst_opcode <> NOP /\ in_revert_forward a.po_fn a.po_state ==>
  in_revert_forward at.po_fn at.po_state
Proof
  strip_tac >>
  drule ptr_paired_prefix_endpoint >> strip_tac >>
  drule ptr_paired_prefix_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_source >> strip_tac >>
  drule ptr_chrono_history_reachable >>
  strip_tac >>
  `MEM a.po_fn C.ctx_functions` by
    (fs[ptr_observation_reachable_def] >>
     drule ptr_frame_context_membership >> simp[]) >>
  irule ptr_paired_cursor_forwarding >>
  qexistsl_tac [`a`, `lp`] >> simp[EVERY_MEM] >>
  rpt strip_tac >>
  `inst_wf inst` by
    (fs[EVERY_MEM, fn_inst_wf_def, fn_insts_MEM] >> metis_tac[]) >>
  gvs[inst_wf_def]
QED

Theorem ptr_paired_history_window_step[local]:
  EVERY (\g. ALL_DISTINCT (fn_labels g)) ctx.ctx_functions /\
  ptr_chrono_history vs ctx h a /\ ptr_chrono_step ctx a b /\
  (in_revert_forward a.po_fn a.po_state \/
   (?bb i j. lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
     revert_forward_pair bb i j /\
     i < a.po_state.vs_inst_idx /\ a.po_state.vs_inst_idx <= j)) ==>
  ?bb i j. lookup_block b.po_state.vs_current_bb b.po_fn.fn_blocks = SOME bb /\
    revert_forward_pair bb i j /\
    i < b.po_state.vs_inst_idx /\ b.po_state.vs_inst_idx <= j
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels a.po_fn)` by
    (drule ptr_chrono_history_reachable >>
     simp[ptr_observation_reachable_def] >> strip_tac >>
     drule ptr_frame_context_membership >> fs[EVERY_MEM] >> metis_tac[]) >>
  `?win p q. lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME win /\
    revert_forward_pair win p q /\
    p <= a.po_state.vs_inst_idx /\ a.po_state.vs_inst_idx <= q` by
    (gvs[in_revert_forward_def, revert_forward_at_def] >>
     metis_tac[revert_forward_pair_def, LESS_OR_EQ]) >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (qpat_x_assum `ptr_chrono_step _ _ _` mp_tac >>
     simp[Once ptr_chrono_step_cases] >> rpt strip_tac >>
     gvs[ptr_observe_def]) >>
  `get_instruction win a.po_state.vs_inst_idx = SOME a.po_inst` by
    (fs[active_inst_def, fn_labels_def] >>
     rename1 `MEM activebb a.po_fn.fn_blocks` >>
     `lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME activebb` by
       (irule MEM_lookup_block >> simp[]) >>
     gvs[get_instruction_def]) >>
  `a.po_state.vs_inst_idx <> q` by
    (strip_tac >>
     `a.po_inst.inst_opcode = REVERT` by gvs[revert_forward_pair_def] >>
     qpat_x_assum `ptr_chrono_step _ _ _` mp_tac >>
     simp[Once ptr_chrono_step_cases] >> rpt strip_tac >>
     gvs[ptr_observe_def, is_terminator_def] >>
     metis_tac[step_revert_no_normal]) >>
  `a.po_inst.inst_opcode = ASSIGN \/
   a.po_inst.inst_opcode = RETURNDATACOPY` by
    (Cases_on `a.po_state.vs_inst_idx = p` >>
     gvs[revert_forward_pair_def] >>
     `p < a.po_state.vs_inst_idx /\ a.po_state.vs_inst_idx < q` by decide_tac >>
     metis_tac[]) >>
  `b.po_fn = a.po_fn /\
   b.po_state.vs_current_bb = a.po_state.vs_current_bb /\
   b.po_state.vs_inst_idx = SUC a.po_state.vs_inst_idx` by
    (qpat_x_assum `ptr_chrono_step _ _ _` mp_tac >>
     simp[Once ptr_chrono_step_cases] >> rpt strip_tac >>
     gvs[ptr_observe_def, is_terminator_def] >>
     (FIRST [gvs[step_inst_non_invoke]] >>
       FIRST [gvs[step_inst_base_def, AllCaseEqs()]]) >>
     simp[update_var_def, write_memory_with_expansion_def, write_memory_def]) >>
  qexistsl_tac [`win`, `p`, `q`] >> simp[]
QED

(* Conditional integration only: the universal step premise is not discharged.
   A history that runs a revert forwarding's RETURNDATACOPY leaves the paired
   prefix there and stays inside the forwarding window up to its REVERT. *)
Theorem ptr_paired_history_append_guard:
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  EVERY (\n. Q (EL n h)) done /\
  Q a ==>
  EVERY (\n. Q (EL n (h ++ delta))) (done ++ [LENGTH h - 1])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule ptr_paired_prefix_samples >> strip_tac >>
  drule ptr_paired_prefix_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_source >> strip_tac >>
  drule ptr_chrono_history_end >> strip_tac >>
  `0 < LENGTH h` by (Cases_on `h` >> gvs[]) >>
  `EL (LENGTH h - 1) h = a` by
    (qpat_x_assum `LAST h = a` mp_tac >> simp[LAST_EL, PRE_SUB1]) >>
  simp[EVERY_APPEND] >> conj_tac
  >- (fs[ptr_paired_samples_def, ptr_sample_list_def, EVERY_MEM] >>
      qx_gen_tac `n` >> strip_tac >>
      `n < LENGTH h` by metis_tac[] >>
      simp[EL_APPEND_EQN] >> metis_tac[]) >>
  simp[EL_APPEND_EQN]
QED

Theorem ptr_paired_history_safe_append:
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  EVERY (\n. ~in_revert_forward (EL n h).po_fn (EL n h).po_state) done /\
  ~in_revert_forward a.po_fn a.po_state ==>
  EVERY (\n. ~in_revert_forward (EL n (h ++ delta)).po_fn
    (EL n (h ++ delta)).po_state) (done ++ [LENGTH h - 1])
Proof
  ACCEPT_TAC (BETA_RULE
    (Q.INST [`Q` |-> `\x. ~in_revert_forward x.po_fn x.po_state`]
       ptr_paired_history_append_guard))
QED

Theorem ptr_paired_prefix_source_while:
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                         (EL n h).po_fn (EL n h).po_state) done ==>
  frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
    vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state
Proof
  strip_tac >>
  drule ptr_paired_prefix_memory >> strip_tac >>
  drule ptr_paired_memory_departures >> strip_tac >>
  `EVERY (\x. ~decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT h)` by
    (qpat_assum `MAP _ done = FRONT h` (SUBST1_TAC o SYM) >> simp[EVERY_MAP]) >>
  drule_all ptr_paired_memory_source_while >> simp[]
QED

Theorem cp_paired_coverage_step:
  C.ctx_entry = Ct.ctx_entry /\
  LIST_REL (ptr_paired_code R lp positions) C.ctx_functions Ct.ctx_functions /\
  ptr_stage_placements Ct positions /\ vs.vs_vars = FEMPTY /\
  EVERY (\f. first_block_no_phi f /\ fn_inst_wf f /\
    EVERY bb_well_formed f.fn_blocks /\
    (!i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
      IS_SOME (FLOOKUP (lp f) (Allocation i.inst_id)))) C.ctx_functions /\
  EVERY (\g. ALL_DISTINCT (fn_labels g)) Ct.ctx_functions /\
  (!f g. ptr_paired_code R lp positions f g ==> g.fn_name = f.fn_name) /\
  (!h a ht at done tokens registry births PT TG saved entries H calls ws.
    ptr_paired_prefix R lp positions lo vs C Ct
      h a ht at done tokens registry births PT TG saved entries H calls ws /\
    EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                           (EL n h).po_fn (EL n h).po_state) done /\
    decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
    decode_stop at.po_prov at.po_taint at.po_fn at.po_state) /\
  (!h a ht at done tokens registry births PT TG saved entries H calls ws zt.
    ptr_paired_prefix R lp positions lo vs C Ct
      h a ht at done tokens registry births PT TG saved entries H calls ws /\
    EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                           (EL n h).po_fn (EL n h).po_state) done /\
    a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
    at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst /\
    ~in_revert_forward a.po_fn a.po_state /\
    frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
      vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
    ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
    ptr_chrono_step Ct at zt ==>
    ?delta z tokens' registry' births' PT' TG' saved' entries' snapshots calls' ws'.
      delta <> [] /\ LENGTH snapshots = LENGTH delta /\
      ptr_paired_prefix R lp positions lo vs C Ct
        (h ++ delta) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
        tokens' registry' births' PT' TG' saved' entries'
        (H ++ snapshots) calls' ws' /\
      z.po_state.vs_inst_idx = zt.po_state.vs_inst_idx /\
      zt.po_inst = concretize_inst_with_positions (lp z.po_fn) z.po_inst) /\
  ptr_chrono_history vs Ct ht at /\ ptr_chrono_step Ct at zt /\
  ((ptr_paired_prefix R lp positions lo vs C Ct
      h a ht at done tokens registry births PT TG saved entries H calls ws /\
    EVERY (\n. ~in_revert_forward (EL n h).po_fn (EL n h).po_state) done /\
    EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                           (EL n h).po_fn (EL n h).po_state) done /\
    frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
      vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
    a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
    at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst) \/
   (?bb i j. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
     revert_forward_pair bb i j /\
     i < at.po_state.vs_inst_idx /\ at.po_state.vs_inst_idx <= j) \/
   (?bb. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
     pure_decode_run (DROP at.po_state.vs_inst_idx bb.bb_instructions) at.po_state /\
     EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT ht))) ==>
  (?delta z tokens' registry' births' PT' TG' saved' entries' snapshots calls' ws'.
    delta <> [] /\ LENGTH snapshots = LENGTH delta /\
    ptr_paired_prefix R lp positions lo vs C Ct
      (h ++ delta) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
      tokens' registry' births' PT' TG' saved' entries'
      (H ++ snapshots) calls' ws' /\
    EVERY (\n. ~in_revert_forward (EL n (h ++ delta)).po_fn (EL n (h ++ delta)).po_state) (done ++ [LENGTH h - 1]) /\
    EVERY (\n. ~decode_stop (EL n (h ++ delta)).po_prov (EL n (h ++ delta)).po_taint
                           (EL n (h ++ delta)).po_fn (EL n (h ++ delta)).po_state) (done ++ [LENGTH h - 1]) /\
    frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
      vs C z.po_stack z.po_params z.po_prov z.po_taint z.po_fn z.po_inst z.po_state /\
    z.po_state.vs_inst_idx = zt.po_state.vs_inst_idx /\
    zt.po_inst = concretize_inst_with_positions (lp z.po_fn) z.po_inst) \/
  (?bb i j. lookup_block zt.po_state.vs_current_bb zt.po_fn.fn_blocks = SOME bb /\
    revert_forward_pair bb i j /\
    i < zt.po_state.vs_inst_idx /\ zt.po_state.vs_inst_idx <= j) \/
  (?bb. lookup_block zt.po_state.vs_current_bb zt.po_fn.fn_blocks = SOME bb /\
    pure_decode_run (DROP zt.po_state.vs_inst_idx bb.bb_instructions) zt.po_state /\
    EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT (ht ++ [zt])))
Proof
  rpt strip_tac >>
  rename1 `ptr_chrono_history vs Ct target at` >>
  `ALL_DISTINCT (fn_labels at.po_fn)` by
    (drule ptr_chrono_history_reachable >>
     simp[ptr_observation_reachable_def] >> strip_tac >>
     drule ptr_frame_context_membership >> fs[EVERY_MEM] >> metis_tac[])
  >- (Cases_on `in_revert_forward a.po_fn a.po_state`
      >- (disj2_tac >> disj1_tac >>
          `EVERY fn_inst_wf C.ctx_functions` by
            (fs[EVERY_MEM] >> metis_tac[]) >>
          `a.po_inst.inst_opcode <> NOP` by
            (drule ptr_paired_prefix_endpoint >> strip_tac >>
             fs[concretizePtrPairedFieldsTheory.ptr_paired_cursor_def, in_revert_forward_def] >>
             `get_instruction bb a.po_state.vs_inst_idx = SOME a.po_inst` by
               gvs[get_instruction_def,
                   concretizePtrPrefixLedgerTheory.ptr_ledger_block_alignment_def, LENGTH_COUNT_LIST] >>
             drule_all revert_forward_at_opcode >> strip_tac >> gvs[]) >>
          drule_all ptr_paired_history_forwarding_transport >> strip_tac >>
          metis_tac[ptr_paired_history_window_step]) >>
      Cases_on `decode_stop a.po_prov a.po_taint a.po_fn a.po_state`
      >- (disj2_tac >> disj2_tac >>
          `decode_stop at.po_prov at.po_taint at.po_fn at.po_state` by
            (qpat_assum `!h a ht at done tokens registry births PT TG saved entries H calls ws.
              _ ==> decode_stop at.po_prov at.po_taint at.po_fn at.po_state`
              (drule_all_then ACCEPT_TAC)) >>
          qpat_assum `decode_stop at.po_prov at.po_taint at.po_fn at.po_state`
            (mp_tac o REWRITE_RULE [ptrDisciplineTheory.decode_stop_def,
              decodeAbortDefsTheory.in_decode_abort_prefix_def]) >>
          strip_tac >>
          drule_all concretizeDecodeSuffixTheory.ptr_chrono_decode_abort_successor >>
          strip_tac >>
          qexists_tac `bb` >> simp[rich_listTheory.FRONT_APPEND, EXISTS_MEM] >>
          qexists_tac `at` >>
          drule ptr_chrono_history_end >> strip_tac >>
          metis_tac[rich_listTheory.MEM_LAST_NOT_NIL]) >>
      disj1_tac >>
      qpat_x_assum `!h a ht at done tokens registry births PT TG saved entries H calls ws zt. _`
        (drule_all_then strip_assume_tac) >>
      `EVERY (\n. ~in_revert_forward (EL n (h ++ delta)).po_fn
        (EL n (h ++ delta)).po_state) (done ++ [LENGTH h - 1])` by
        (irule ptr_paired_history_safe_append >>
         rpt (goal_assum (drule_at Any)) >> simp[]) >>
      `EVERY (\n. ~decode_stop (EL n (h ++ delta)).po_prov
                             (EL n (h ++ delta)).po_taint
                             (EL n (h ++ delta)).po_fn
                             (EL n (h ++ delta)).po_state)
         (done ++ [LENGTH h - 1])` by
        (irule (BETA_RULE
           (Q.INST [`Q` |-> `\x. ~decode_stop x.po_prov x.po_taint x.po_fn x.po_state`]
             ptr_paired_history_append_guard)) >>
         rpt (goal_assum (drule_at Any)) >> simp[]) >>
      qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ (_ ++ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (irule_at Any) >> simp[] >>
      drule_all ptr_paired_prefix_source_while >> simp[])
  >- (disj2_tac >> disj1_tac >>
      `?bb i j. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
        revert_forward_pair bb i j /\
        i < at.po_state.vs_inst_idx /\ at.po_state.vs_inst_idx <= j` by metis_tac[] >>
      drule ptr_paired_history_window_step >>
      disch_then drule >> disch_then drule >> simp[] >> metis_tac[]) >>
  disj2_tac >> disj2_tac >>
  drule_all concretizeDecodeSuffixTheory.ptr_chrono_pure_decode_successor >>
  strip_tac >> qexists_tac `bb` >> simp[rich_listTheory.FRONT_APPEND] >>
  drule ptr_chrono_history_end >> strip_tac >>
  qpat_assum `target <> []` (mp_tac o MATCH_MP APPEND_FRONT_LAST) >>
  disch_then (fn th => CONV_TAC (RAND_CONV (REWR_CONV (GSYM th)))) >>
  simp[EXISTS_APPEND]
QED

Theorem ptr_paired_history_coverage_safe:
  C.ctx_entry = Ct.ctx_entry /\
  LIST_REL (ptr_paired_code R lp positions) C.ctx_functions Ct.ctx_functions /\
  ptr_stage_placements Ct positions /\ vs.vs_vars = FEMPTY /\
  EVERY (\f. first_block_no_phi f /\ fn_inst_wf f /\
    EVERY bb_well_formed f.fn_blocks /\
    (!i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
      IS_SOME (FLOOKUP (lp f) (Allocation i.inst_id)))) C.ctx_functions /\
  EVERY (\g. ALL_DISTINCT (fn_labels g)) Ct.ctx_functions /\
  (!f g. ptr_paired_code R lp positions f g ==> g.fn_name = f.fn_name) /\
  (!h a ht at done tokens registry births PT TG saved entries H calls ws.
    ptr_paired_prefix R lp positions lo vs C Ct
      h a ht at done tokens registry births PT TG saved entries H calls ws /\
    EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                           (EL n h).po_fn (EL n h).po_state) done /\
    decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
    decode_stop at.po_prov at.po_taint at.po_fn at.po_state) /\
  (!h a ht at done tokens registry births PT TG saved entries H calls ws zt.
    ptr_paired_prefix R lp positions lo vs C Ct
      h a ht at done tokens registry births PT TG saved entries H calls ws /\
    EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                           (EL n h).po_fn (EL n h).po_state) done /\
    a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
    at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst /\
    ~in_revert_forward a.po_fn a.po_state /\
    frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
      vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
    ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
    ptr_chrono_step Ct at zt ==>
    ?delta z tokens' registry' births' PT' TG' saved' entries' snapshots calls' ws'.
      delta <> [] /\ LENGTH snapshots = LENGTH delta /\
      ptr_paired_prefix R lp positions lo vs C Ct
        (h ++ delta) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
        tokens' registry' births' PT' TG' saved' entries'
        (H ++ snapshots) calls' ws' /\
      z.po_state.vs_inst_idx = zt.po_state.vs_inst_idx /\
      zt.po_inst = concretize_inst_with_positions (lp z.po_fn) z.po_inst) ==>
  !ht at. ptr_chrono_history vs Ct ht at ==>
    (?h a done tokens registry births PT TG saved entries H calls ws.
      ptr_paired_prefix R lp positions lo vs C Ct
        h a ht at done tokens registry births PT TG saved entries H calls ws /\
      EVERY (\n. ~in_revert_forward (EL n h).po_fn (EL n h).po_state) done /\
      EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                             (EL n h).po_fn (EL n h).po_state) done /\
      frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
        vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
      a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
      at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst) \/
    (?bb i j. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
      revert_forward_pair bb i j /\
      i < at.po_state.vs_inst_idx /\ at.po_state.vs_inst_idx <= j) \/
    (?bb. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
      pure_decode_run (DROP at.po_state.vs_inst_idx bb.bb_instructions) at.po_state /\
      EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT ht))
Proof
  disch_tac >> rpt gen_tac >> pop_assum mp_tac >>
  once_rewrite_tac[AND_IMP_INTRO] >>
  once_rewrite_tac[CONJ_COMM] >> pure_once_rewrite_tac[GSYM AND_IMP_INTRO] >>
  Induct_on `ptr_chrono_history vs Ct ht at` >>
  rpt strip_tac
  >- (disj1_tac >>
      `ptr_chrono_history vs Ct
         [ptr_observe [] [] FEMPTY entry_taint fn inst s1]
         (ptr_observe [] [] FEMPTY entry_taint fn inst s1)` by
        metis_tac[ptr_chrono_history_rules] >>
      `(ptr_observe [] [] FEMPTY entry_taint fn inst s1).po_stack = []` by
        simp[ptr_observe_def] >>
      drule_all ptr_paired_context_root >>
      disch_then (qspec_then `lo` strip_assume_tac) >>
      fs[ptr_observe_def] >>
      qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (irule_at Any) >> simp[] >>
      drule (SIMP_RULE (srw_ss()) []
        (Q.INST [`done` |-> `[]:num list`] ptr_paired_prefix_source_while)) >>
      simp[]) >>
  rename1 `ptr_chrono_history vs Ct target at` >>
  rename1 `ptr_chrono_step Ct at zt` >>
  qpat_x_assum `_ ==> _ \/ _` mp_tac >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  (mp_tac (Q.INST [`ht` |-> `target`] cp_paired_coverage_step) >>
   (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >> strip_tac
   >- (disj1_tac >>
       qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ (_ ++ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _`
         (irule_at Any) >> simp[])
   >- (disj2_tac >> disj1_tac >> metis_tac[]) >>
   disj2_tac >> disj2_tac >> metis_tac[])
QED

Theorem ptr_paired_history_coverage:
  C.ctx_entry = Ct.ctx_entry /\
  LIST_REL (ptr_paired_code R lp positions) C.ctx_functions Ct.ctx_functions /\
  ptr_stage_placements Ct positions /\ vs.vs_vars = FEMPTY /\
  EVERY (\f. first_block_no_phi f /\ fn_inst_wf f /\
    EVERY bb_well_formed f.fn_blocks /\
    (!i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
      IS_SOME (FLOOKUP (lp f) (Allocation i.inst_id)))) C.ctx_functions /\
  EVERY (\g. ALL_DISTINCT (fn_labels g)) Ct.ctx_functions /\
  (!f g. ptr_paired_code R lp positions f g ==> g.fn_name = f.fn_name) /\
  (!h a ht at done tokens registry births PT TG saved entries H calls ws.
    ptr_paired_prefix R lp positions lo vs C Ct
      h a ht at done tokens registry births PT TG saved entries H calls ws /\
    EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                           (EL n h).po_fn (EL n h).po_state) done /\
    decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
    decode_stop at.po_prov at.po_taint at.po_fn at.po_state) /\
  (!h a ht at done tokens registry births PT TG saved entries H calls ws zt.
    ptr_paired_prefix R lp positions lo vs C Ct
      h a ht at done tokens registry births PT TG saved entries H calls ws /\
    EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                           (EL n h).po_fn (EL n h).po_state) done /\
    a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
    at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst /\
    ~in_revert_forward a.po_fn a.po_state /\
    frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
      vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
    ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
    ptr_chrono_step Ct at zt ==>
    ?delta z tokens' registry' births' PT' TG' saved' entries' snapshots calls' ws'.
      delta <> [] /\ LENGTH snapshots = LENGTH delta /\
      ptr_paired_prefix R lp positions lo vs C Ct
        (h ++ delta) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
        tokens' registry' births' PT' TG' saved' entries'
        (H ++ snapshots) calls' ws' /\
      z.po_state.vs_inst_idx = zt.po_state.vs_inst_idx /\
      zt.po_inst = concretize_inst_with_positions (lp z.po_fn) z.po_inst) ==>
  !ht at. ptr_chrono_history vs Ct ht at ==>
    (?h a done tokens registry births PT TG saved entries H calls ws.
      ptr_paired_prefix R lp positions lo vs C Ct
        h a ht at done tokens registry births PT TG saved entries H calls ws /\
      EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                             (EL n h).po_fn (EL n h).po_state) done /\
      frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
        vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
      a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
      at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst) \/
    (?bb i j. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
      revert_forward_pair bb i j /\
      i < at.po_state.vs_inst_idx /\ at.po_state.vs_inst_idx <= j) \/
    (?bb. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
      pure_decode_run (DROP at.po_state.vs_inst_idx bb.bb_instructions) at.po_state /\
      EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT ht))
Proof
  disch_then (mp_tac o MATCH_MP ptr_paired_history_coverage_safe) >>
  rpt strip_tac >>
  qpat_assum `!ht at. ptr_chrono_history _ _ _ _ ==> _`
    (drule_then strip_assume_tac)
  >- (disj1_tac >> rpt (goal_assum (drule_at Any)) >> simp[]) >>
  metis_tac[]
QED
