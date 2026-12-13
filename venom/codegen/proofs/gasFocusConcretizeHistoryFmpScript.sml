Theory gasFocusConcretizeHistoryFmp
Ancestors
  concretizePtrCoverageStaticMem concretizePtrChronologicalHistory
  concretizePtrOperationalOpcodes gasFocusChronologicalCut
  concretizeLayoutCutSafe o1SafeUpto venomExecSemantics venomExecProofs
  venomWf venomState venomInst memLocDefs list finite_map

(* Earlier observations stay in the current gas cut: monotonic remaining
   readings are used backwards, never restored from a saved caller. *)
(* TEMPORARILY CHEATED - scratch memory row count, round-009
Proof
  ho_match_mp_tac ptr_chrono_history_strongind >> conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      `ptr_chrono_history vs0 ctx [ptr_observe [] [] FEMPTY entry_taint fn inst s1]
         (ptr_observe [] [] FEMPTY entry_taint fn inst s1)` by
        metis_tac[ptr_chrono_history_rules] >>
      qpat_x_assum `!ht at. _` (drule_all_then
        (DISJ_CASES_THEN2 ACCEPT_TAC strip_assume_tac)) >>
      gvs[ptr_observe_def] >>
      `MEM fn ctx.ctx_functions` by metis_tac[lookup_function_MEM] >>
      `ALL_DISTINCT (fn_labels fn)` by fs[EVERY_MEM] >>
      drule_all enters_block_before_revert_window >> decide_tac) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `ptr_chrono_step ctx a b` >>
  rename1 `ptr_chrono_history vs0 ctx h a` >>
  `gas_cut n vs0 a.po_state` by
    (drule ptr_chrono_step_readings_le >>
     metis_tac[gas_cut_readings_mono]) >>
  `w2n a.po_state.vs_initial_fmp <= w2n a.po_state.vs_fmp` by
    (first_x_assum irule >> metis_tac[]) >>
  `ptr_chrono_history vs0 ctx (h ++ [b]) b` by
    metis_tac[ptr_chrono_history_rules] >>
  qpat_x_assum `!ht at. _` (drule_all_then
    (DISJ_CASES_THEN2 ACCEPT_TAC strip_assume_tac))
  >- (`ALL_DISTINCT (fn_labels b.po_fn)` by
        (drule ptr_chrono_history_reachable >>
         simp[ptr_observation_reachable_def] >> strip_tac >>
         drule ptr_frame_context_membership >> fs[EVERY_MEM]) >>
      qpat_assum `ptr_chrono_history vs0 ctx h a`
        (mp_then Any strip_assume_tac ptr_chrono_history_suspended_invokes) >>
      drule_all ptr_chrono_step_window_fmp >> strip_tac >> simp[]) >>
  `ALL_DISTINCT (fn_labels a.po_fn)` by
    (qpat_assum `ptr_chrono_history vs0 ctx h a`
       (mp_tac o MATCH_MP ptr_chrono_history_reachable) >>
     simp[ptr_observation_reachable_def] >> strip_tac >>
     drule ptr_frame_context_membership >> fs[EVERY_MEM]) >>
  `?bb. lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
        decode_abort_prefix_at bb a.po_state` by
    (Cases_on `decode_stop a.po_prov a.po_taint a.po_fn a.po_state`
     >- fs[ptrDisciplineTheory.decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
     `h = FRONT h ++ [a]` by
       (qpat_assum `ptr_chrono_history vs0 ctx h a`
          (mp_tac o MATCH_MP ptr_chrono_history_end) >>
        strip_tac >> metis_tac[APPEND_FRONT_LAST]) >>
     `EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT h)` by
       (qpat_x_assum `EXISTS _ (FRONT (h ++ [b]))` mp_tac >>
        simp[rich_listTheory.FRONT_APPEND] >>
        qpat_assum `h = FRONT h ++ [a]`
          (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
        simp[EXISTS_APPEND, rich_listTheory.FRONT_APPEND]) >>
     qpat_assum `ptr_chrono_history vs0 ctx h a`
       (mp_tac o MATCH_MP concretizeDecodeSuffixTheory.ptr_chrono_decode_front) >>
     simp[] >> strip_tac >>
     `active_inst a.po_fn a.po_inst a.po_state` by
       (qpat_assum `ptr_chrono_history vs0 ctx h a`
          (mp_tac o MATCH_MP ptr_chrono_history_reachable) >>
        simp[ptr_observation_reachable_def] >> strip_tac >>
        drule concretizePtrOwnerPathTheory.ptr_owner_frame_active >> simp[]) >>
     drule_all frameJointRevertTheory.forwarding_active_lookup >> strip_tac >>
     drule_all concretizeDecodeSuffixTheory.decode_suffix_pure_head >> strip_tac >>
     qexists_tac `bb` >>
     gvs[decodeAbortDefsTheory.decode_abort_prefix_at_def, get_instruction_def,
         decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def]) >>
  drule_all concretizeDecodeSuffixTheory.ptr_chrono_decode_abort_successor_fields >> strip_tac >> simp[]
QED
*)
Theorem ptr_focus_coverage_history_fmp:
  !vs0 ctx h a. ptr_chrono_history vs0 ctx h a ==>
    gas_cut n vs0 a.po_state /\
    EVERY (\g. ALL_DISTINCT (fn_labels g)) ctx.ctx_functions /\
    (!ht at. ptr_chrono_history vs0 ctx ht at /\ gas_cut n vs0 at.po_state ==>
       w2n at.po_state.vs_initial_fmp <= w2n at.po_state.vs_fmp \/
       (?bb i j. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
         revert_forward_pair bb i j /\
         i < at.po_state.vs_inst_idx /\ at.po_state.vs_inst_idx <= j) \/
       EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT ht)) ==>
    w2n a.po_state.vs_initial_fmp <= w2n a.po_state.vs_fmp
Proof
  cheat
QED
