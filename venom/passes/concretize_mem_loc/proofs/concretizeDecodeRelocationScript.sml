Theory concretizeDecodeRelocation
Ancestors
  concretizeDecodeCutGhosts concretizePtrDecodeCut concretizeDecodeTargetStop
  concretizePtrPairedPrefix concretizePtrPairedFields concretizePtrStructuralTrace
  concretizePtrStructuralTranscript concretizePtrChronologicalHistory
  concretizePtrOperationalOpcodes concretizePtrOwnershipErasure concretizePtrOpaqueRetpc
  concretizePtrRequestHistory concretizePtrValueTransport concretizePtrStagePlacements
  concretizePtrStageBounds concretizePtrPlacementBounds concretizePtrLedgerAlignment
  concretizeDecodeAnchor concretizeDecodeRun decodeAbortDefs ptrDiscipline
  o1PassContract venomPassSchedule unitMemInv venomWf venomInst venomState venomExecSemantics
  unitLabelMapIdentity concretizePtrSourceOwnership finite_map list rich_list option pred_set words arithmetic

Theorem ptr_decode_compose_lookup:
  (!site. FLOOKUP at.po_prov v = SOME site ==>
    FLOOKUP a.po_prov v = SOME site /\ FLOOKUP TG v = NONE) /\
  (!site. FLOOKUP TG v = NONE /\ FLOOKUP a.po_prov v = SOME site ==>
    FLOOKUP at.po_prov v = SOME site) /\
  lookup_var v t = OPTION_MAP (reloc_var_val at.po_prov target_move v)
    (lookup_var v at.po_state) /\
  lookup_var v at.po_state = OPTION_MAP (reloc_var_val a.po_prov layout_move v)
    (lookup_var v a.po_state) /\
  (FLOOKUP TG v = NONE ==> layout_move v = FST (THE (FLOOKUP a.po_prov v))) ==>
  lookup_var v t = OPTION_MAP (reloc_var_val a.po_prov
    (\v. if FLOOKUP TG v = NONE then target_move v else layout_move v) v)
    (lookup_var v a.po_state)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `FLOOKUP TG v` >> Cases_on `FLOOKUP a.po_prov v` >>
  Cases_on `FLOOKUP at.po_prov v` >> gvs[] >>
  Cases_on `lookup_var v a.po_state` >> gvs[reloc_var_val_def, WORD_ADD_SUB] >>
  rename1 `FLOOKUP a.po_prov v = SOME site` >> PairCases_on `site` >>
  simp[WORD_ADD_SUB]
QED

Theorem ptr_decode_relocated_aligned_run:
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  ptr_paired_cursor lp a at /\
  active_inst a.po_fn a.po_inst a.po_state /\
  lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bbt /\
  (!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
    (move v = b \/ move v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> move u = move v) /\
  (!v. ~retpc_var a.po_fn v /\ op_taint a.po_taint (Var v) = {} ==>
    lookup_var v t = OPTION_MAP (reloc_var_val a.po_prov move v) (lookup_var v a.po_state)) /\
  (!v. ~retpc_var a.po_fn v /\ IS_SOME (lookup_var v a.po_state) ==> IS_SOME (lookup_var v t)) /\
  t.vs_labels = a.po_state.vs_labels /\ t.vs_call_ctx = a.po_state.vs_call_ctx /\
  t.vs_returndata = a.po_state.vs_returndata /\ t.vs_code = a.po_state.vs_code /\
  t.vs_data_section = a.po_state.vs_data_section ==>
  if at.po_state.vs_inst_idx < LENGTH bbt.bb_instructions /\
     MEM (EL at.po_state.vs_inst_idx bbt.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
  then ?m t' out.
    read_window_anchored bbt.bb_instructions at.po_state.vs_inst_idx m /\
    step_inst_base (EL at.po_state.vs_inst_idx bbt.bb_instructions) t = OK t' /\
    (EL at.po_state.vs_inst_idx bbt.bb_instructions).inst_outputs = [out] /\
    !v. pure_decode_run (TAKE (m - at.po_state.vs_inst_idx)
          (DROP (SUC at.po_state.vs_inst_idx) bbt.bb_instructions))
        (update_var out v t' with vs_inst_idx := SUC t.vs_inst_idx)
  else pure_decode_run (DROP at.po_state.vs_inst_idx bbt.bb_instructions) t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ptr_decode_cursor_prefix >> strip_tac >> gvs[] >>
  fs[ptr_paired_cursor_def] >>
  `a.po_inst.inst_opcode <> NOP /\ a.po_inst.inst_opcode <> ALLOCA` by
    metis_tac[ptr_decode_cursor_opcode] >>
  `EL at.po_state.vs_inst_idx indices = a.po_state.vs_inst_idx` by
    (CCONTR_TAC >> `a.po_state.vs_inst_idx < EL at.po_state.vs_inst_idx indices` by decide_tac >>
     metis_tac[LESS_EQ_REFL]) >>
  `at.po_state.vs_inst_idx < LENGTH bbt.bb_instructions /\
   EL at.po_state.vs_inst_idx bbt.bb_instructions = a.po_inst` by
    (drule ptr_ledger_alignment_cursor >> strip_tac >>
     first_x_assum (qspec_then `at.po_state.vs_inst_idx` mp_tac) >>
     simp[] >> strip_tac >>
     irule concretizeStepStructureTheory.concretize_positions_unchanged >>
     qpat_assum `a.po_inst = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `bt = bbt with bb_instructions :=
    REPLICATE t.vs_inst_idx a.po_inst ++ DROP at.po_state.vs_inst_idx bbt.bb_instructions` >>
  `!prefix tail. DROP a.po_state.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
     EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) prefix ==>
     ?tail'. DROP t.vs_inst_idx bt.bb_instructions = prefix ++ tail'` by
    simp[Abbr `bt`, rich_listTheory.DROP_APPEND] >>
  Cases_on `at.po_state.vs_inst_idx < LENGTH bbt.bb_instructions /\
    ((EL at.po_state.vs_inst_idx bbt.bb_instructions).inst_opcode = MLOAD \/
     (EL at.po_state.vs_inst_idx bbt.bb_instructions).inst_opcode = ILOAD \/
     (EL at.po_state.vs_inst_idx bbt.bb_instructions).inst_opcode = SHA3)` >>
  first_assum (fn th => PURE_REWRITE_TAC [th, AND_CLAUSES, COND_CLAUSES])
  >- (`MEM a.po_inst.inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[MEM] >>
      mp_tac (Q.INST [`s` |-> `a.po_state`, `fn` |-> `a.po_fn`,
        `G` |-> `a.po_prov`, `tn` |-> `a.po_taint`, `reloc` |-> `move`,
        `inst` |-> `a.po_inst`, `bb'` |-> `bt`] decode_stop_relocated_read_window) >>
      (impl_tac >- fs[]) >> strip_tac >>
      `DROP (SUC t.vs_inst_idx) bt.bb_instructions =
       DROP (SUC at.po_state.vs_inst_idx) bbt.bb_instructions` by
        simp[Abbr `bt`, DROP_DROP, ADD1, rich_listTheory.DROP_APPEND] >>
      `read_window_anchored bbt.bb_instructions at.po_state.vs_inst_idx
        (at.po_state.vs_inst_idx + (m - a.po_state.vs_inst_idx))` by
        (irule concretize_read_window_anchored_offset >> simp[] >>
         qexistsl_tac [`indices`,`lp a.po_fn`,`bb.bb_instructions`] >> simp[]) >>
      qexistsl_tac [`at.po_state.vs_inst_idx + (m - a.po_state.vs_inst_idx)`,`t'`,`out`] >>
      qpat_assum `EL at.po_state.vs_inst_idx bbt.bb_instructions = a.po_inst` SUBST1_TAC >>
      simp[] >>
      qpat_assum `DROP (SUC t.vs_inst_idx) bt.bb_instructions = _` (fn th =>
        qpat_assum `!v. pure_decode_run _ _` (ACCEPT_TAC o PURE_REWRITE_RULE [th]))) >>
  `~MEM a.po_inst.inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[MEM] >>
  mp_tac (Q.INST [`s` |-> `a.po_state`, `fn` |-> `a.po_fn`,
        `G` |-> `a.po_prov`, `tn` |-> `a.po_taint`, `reloc` |-> `move`,
        `inst` |-> `a.po_inst`, `bb'` |-> `bt`]
        decode_stop_relocated_pure_run) >>
  (impl_tac >- simp[]) >>
  simp[Abbr `bt`, rich_listTheory.DROP_APPEND]
QED

Theorem ptr_decode_reloc_ok_from_layout:
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  ptr_paired_cursor lp a at /\
  active_inst a.po_fn a.po_inst a.po_state /\
  lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bbt /\
  (!v. FLOOKUP (TG : (string, num # num) fmap) v = NONE ==>
    layout_move v = FST (THE (FLOOKUP a.po_prov v))) /\
  (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> FLOOKUP TG u = FLOOKUP TG v) /\
  (!v site. FLOOKUP at.po_prov v = SOME site ==>
    FLOOKUP a.po_prov v = SOME site /\ FLOOKUP TG v = NONE) /\
  (!v site. FLOOKUP TG v = NONE /\ FLOOKUP a.po_prov v = SOME site ==>
    FLOOKUP at.po_prov v = SOME site) /\
  (!v. ~retpc_var a.po_fn v ==> ~retpc_var at.po_fn v) /\
  (!op. op_taint at.po_taint op SUBSET op_taint a.po_taint op) /\
  (!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
    (layout_move v = b \/ layout_move v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> layout_move v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> layout_move u = layout_move v) /\
  (!v. ~retpc_var a.po_fn v /\ op_taint a.po_taint (Var v) = {} ==>
    lookup_var v at.po_state =
      OPTION_MAP (reloc_var_val a.po_prov layout_move v) (lookup_var v a.po_state)) /\
  (!v. ~retpc_var a.po_fn v /\ IS_SOME (lookup_var v a.po_state) ==>
    IS_SOME (lookup_var v at.po_state)) /\
  at.po_state.vs_labels = a.po_state.vs_labels /\
  at.po_state.vs_call_ctx = a.po_state.vs_call_ctx /\
  at.po_state.vs_returndata = a.po_state.vs_returndata /\
  at.po_state.vs_code = a.po_state.vs_code /\
  at.po_state.vs_data_section = a.po_state.vs_data_section ==>
  decode_prefix_reloc_ok at.po_prov at.po_taint at.po_fn at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  PURE_ONCE_REWRITE_TAC [decode_prefix_reloc_ok_def] >> qexists_tac `bbt` >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`target_move`,`t`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `move = \v. if FLOOKUP TG v = NONE then target_move v else layout_move v` >>
  `!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
    (move v = b \/ move v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)` by
    (rpt gen_tac >> strip_tac >> Cases_on `FLOOKUP TG v`
     >- (`FLOOKUP at.po_prov v = SOME (b,sz)` by metis_tac[] >>
         qpat_assum `!v b sz. FLOOKUP at.po_prov v = SOME (b,sz) ==> _`
           (drule_then assume_tac o SPEC_ALL) >> asm_simp_tac bool_ss [Abbr `move`]) >>
     qpat_assum `!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
       (layout_move v = b \/ _) /\ _` (drule_then assume_tac o SPEC_ALL) >>
     asm_simp_tac bool_ss [Abbr `move`, option_CLAUSES]) >>
  `!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> move u = move v` by
    (rpt strip_tac >>
     `FLOOKUP TG u = FLOOKUP TG v` by metis_tac[] >>
     Cases_on `FLOOKUP TG v`
     >- (`FLOOKUP at.po_prov u = SOME (b,sz) /\ FLOOKUP at.po_prov v = SOME (b,sz)` by metis_tac[] >>
         simp[Abbr `move`] >> metis_tac[]) >>
     simp[Abbr `move`] >> metis_tac[]) >>
  `!v. ~retpc_var a.po_fn v ==>
    (op_taint a.po_taint (Var v) = {} ==>
     lookup_var v t = OPTION_MAP (reloc_var_val a.po_prov move v) (lookup_var v a.po_state)) /\
    (IS_SOME (lookup_var v a.po_state) ==> IS_SOME (lookup_var v t))` by
    (rpt gen_tac >> disch_tac >> conj_tac
     >- (strip_tac >>
         `op_taint at.po_taint (Var v) = {}` by metis_tac[SUBSET_EMPTY] >>
         mp_tac (Q.INST [`a` |-> `a`, `at` |-> `at`, `TG` |-> `TG`, `v` |-> `v`,
           `t` |-> `t`, `target_move` |-> `target_move`, `layout_move` |-> `layout_move`]
           (INST_TYPE [alpha |-> ``:num # num``] ptr_decode_compose_lookup)) >>
         (impl_tac >- (rpt conj_tac >> metis_tac[])) >>
         asm_simp_tac bool_ss [Abbr `move`]) >>
     metis_tac[]) >>
  mp_tac (Q.INST [`a` |-> `a`, `at` |-> `at`, `lp` |-> `lp`, `bbt` |-> `bbt`,
     `t` |-> `t`, `move` |-> `move`] ptr_decode_relocated_aligned_run) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

Theorem ptr_paired_decode_cursor_reloc_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!n. max_live_eom C' = SOME n ==> n < 2 ** 254) /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                          (EL n h).po_fn (EL n h).po_state) done /\
  fixed_region_reserved lo C /\ EVERY ssa_form C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\ EVERY fn_defs_reach_uses C.ctx_functions /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) ==>
  decode_prefix_reloc_ok at.po_prov at.po_taint at.po_fn at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ptr_paired_decode_cursor_ghosts >> strip_tac >>
  drule ptr_paired_memory_endpoint >> strip_tac >>
  drule ptr_paired_memory_placements >> strip_tac >>
  drule ptr_paired_memory_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_source >> strip_tac >>
  drule ptr_structural_trace_ownership >> strip_tac >>
  drule ptr_chrono_history_reachable >> strip_tac >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (qpat_assum `ptr_observation_reachable _ _ _` (mp_tac o REWRITE_RULE
       [ptr_observation_reachable_def]) >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  `EVERY wf_function C.ctx_functions /\ EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, wf_function_def, fn_inst_wf_def,
        EVERY_MEM, fn_insts_MEM] >> metis_tac[]) >>
  drule_all ptr_source_ownership_prov_erases >> strip_tac >>
  `!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> FLOOKUP TG u = FLOOKUP TG v` by
    (rpt strip_tac >> irule ptr_decode_same_tag >> rpt (goal_assum (drule_at Any))) >>
  drule_all ptr_decode_relocation_witness >>
  disch_then (qx_choose_then `layout_move` (map_every assume_tac o CONJUNCTS)) >>
  `?bbt. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bbt` by
    fs[ptr_paired_cursor_def] >>
  mp_tac (Q.INST [`a` |-> `a`, `at` |-> `at`, `lp` |-> `lp`, `bbt` |-> `bbt`,
    `TG` |-> `TG`, `layout_move` |-> `layout_move`] ptr_decode_reloc_ok_from_layout) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[])) >>
  disch_then ACCEPT_TAC
QED
