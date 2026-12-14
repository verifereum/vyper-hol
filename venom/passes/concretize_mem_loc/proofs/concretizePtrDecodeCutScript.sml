Theory concretizePtrDecodeCut
Ancestors
  concretizePtrPairedPrefix concretizePtrStructuralTrace concretizePtrHistoryCoverage
  concretizePtrStructuralTranscript concretizePtrChronologicalHistory
  concretizePtrDallocaHistoricalMemory concretizePtrLedgerAlignment
  concretizePtrPairedFields concretizePtrRequestHistory
  concretizePtrSourceOwnership concretizePtrPrefixLedger concretizePtrOpaqueRetpc
  concretizePtrValueTransport concretizePtrStagePlacements concretizePtrStageBounds
  concretizePtrPlacementBounds concretizePtrAllocationOwnership
  concretizePtrOwnerSeeds concretizePtrOwnerFloor concretizePtrOperationalOpcodes
  frameRawEndpoints concretizePtrSharedFields concretizePtrTaintContent unitMemInv
  concretizeStepStructure o1PassContract venomPassSchedule venomWf unitTransformDefs unitLabelMapIdentity
  concretizeDecodeAnchor concretizeDecodeRun decodeStopReach decodeAbortDefs
  gasFocusConcretizeHistoricalCut gasFocusConcretizeCutActualWrite
  concretizePtrParamShape o1SafeUpto contextCodegenRelProps[qualified]
  ptrDiscipline venomInst venomState venomExecSemantics finite_map option
  words pred_set rich_list list arithmetic

Theorem ptr_decode_cursor_opcode:
  active_inst fn inst s /\ decode_stop G tn fn s ==>
  inst.inst_opcode <> NOP /\ inst.inst_opcode <> ALLOCA
Proof
  strip_tac >>
  `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
   pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT` by
    metis_tac[decode_frame_window] >>
  gvs[pure_decode_opcode_def, operand_only_opcode_def]
QED

Theorem ptr_decode_cursor_prefix:
  ptr_paired_cursor lp a at /\ active_inst a.po_fn a.po_inst a.po_state /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
  ?bb bbt. lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
    lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bbt /\
    get_instruction bb a.po_state.vs_inst_idx = SOME a.po_inst /\
    !prefix tail. DROP a.po_state.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
      EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
                  pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) prefix ==>
      ?tail'. DROP at.po_state.vs_inst_idx bbt.bb_instructions = prefix ++ tail'
Proof
  strip_tac >>
  `a.po_inst.inst_opcode <> NOP` by
    metis_tac[ptr_decode_cursor_opcode] >>
  fs[ptr_paired_cursor_def] >>
  `a.po_state.vs_inst_idx = EL at.po_state.vs_inst_idx indices` by
    (CCONTR_TAC >>
     `a.po_state.vs_inst_idx < EL at.po_state.vs_inst_idx indices` by decide_tac >>
     metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  `a.po_state.vs_inst_idx < LENGTH bb.bb_instructions` by
    (drule ptr_ledger_alignment_cursor >> strip_tac >>
     first_x_assum (qspec_then `at.po_state.vs_inst_idx` mp_tac) >> simp[]) >>
  simp[get_instruction_def] >>
  rpt strip_tac >>
  drule_all ptr_ledger_alignment_prefix_count >> strip_tac >>
  drule ptr_ledger_alignment_image >> strip_tac >>
  qabbrev_tac `earlier = TAKE (EL at.po_state.vs_inst_idx indices) bb.bb_instructions` >>
  `LENGTH (FILTER (\i. i.inst_opcode <> NOP)
    (MAP (concretize_inst_with_positions (lp a.po_fn)) earlier)) = at.po_state.vs_inst_idx` by
    fs[Abbr `earlier`] >>
  `bb.bb_instructions = earlier ++ prefix ++ tail` by
    (`earlier ++ DROP (EL at.po_state.vs_inst_idx indices) bb.bb_instructions =
      bb.bb_instructions` by
       simp[NoAsms, Abbr `earlier`, TAKE_DROP] >>
     qpat_x_assum `earlier ++ DROP _ _ = _` mp_tac >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> ALLOCA /\ i.inst_opcode <> NOP) prefix` by
    (qpat_x_assum `EVERY _ prefix`
      (assume_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[EVERY_MEM] >> rpt strip_tac >>
     qpat_x_assum `!i. MEM i prefix ==> _` drule >>
     simp[pure_decode_opcode_def, operand_only_opcode_def]) >>
  `MAP (concretize_inst_with_positions (lp a.po_fn)) prefix = prefix` by
    (irule LIST_EQ >> simp[EL_MAP] >> rpt strip_tac >>
     irule concretize_positions_unchanged >> fs[EVERY_EL]) >>
  `FILTER (\i. i.inst_opcode <> NOP) prefix = prefix` by
    fs[FILTER_EQ_ID, EVERY_MEM] >>
  qpat_assum `bb.bb_instructions = earlier ++ prefix ++ tail`
    (fn th => qpat_x_assum `bbt.bb_instructions = _`
      (SUBST1_TAC o ONCE_REWRITE_RULE [th])) >>
  simp[MAP_APPEND, FILTER_APPEND] >>
  qpat_x_assum `LENGTH (FILTER _ (MAP _ earlier)) = _`
    (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
  pure_once_rewrite_tac[GSYM APPEND_ASSOC] >>
  pure_rewrite_tac[DROP_LENGTH_APPEND] >> metis_tac[]
QED

Theorem ptr_decode_same_tag_from_layout:
  ptr_active_alloc_geometry (a.po_state :: MAP (\f. f.cf_state) a.po_stack) /\
  (!w. FLOOKUP a.po_prov w = SOME (b,sz) ==>
    (FLOOKUP TG w = NONE ==> floor <= b) /\
    (!token aid. FLOOKUP TG w = SOME (token,aid) ==>
      ?d. d <= LENGTH a.po_stack /\
        EL (LENGTH a.po_stack - d) tokens = token /\
        FLOOKUP (ptr_owner_view d a).cf_state.vs_allocas aid = SOME (b,sz))) /\
  (!w. FLOOKUP a.po_prov w = SOME (b,sz) /\ IS_SOME (FLOOKUP TG w) ==>
     b + sz <= floor) /\
  FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
  0 < sz ==> FLOOKUP TG u = FLOOKUP TG v
Proof
  strip_tac >>
  Cases_on `FLOOKUP TG u` >> Cases_on `FLOOKUP TG v`
  >- simp[]
  >- (`floor <= b /\ b + sz <= floor` by metis_tac[IS_SOME_DEF] >>
      Q.SUBGOAL_THEN `F` CONTR_TAC >> decide_tac)
  >- (`floor <= b /\ b + sz <= floor` by metis_tac[IS_SOME_DEF] >>
      Q.SUBGOAL_THEN `F` CONTR_TAC >> decide_tac) >>
  rename1 `SOME tagu = SOME tagv` >>
  PairCases_on `tagu` >> PairCases_on `tagv` >>
  `?d. d <= LENGTH a.po_stack /\
    EL (LENGTH a.po_stack - d) tokens = tagu0 /\
    FLOOKUP (ptr_owner_view d a).cf_state.vs_allocas tagu1 = SOME (b,sz)` by
    (qpat_assum `!w. FLOOKUP a.po_prov w = SOME (b,sz) ==> _`
       (qspec_then `u` mp_tac) >> simp[]) >>
  `?d'. d' <= LENGTH a.po_stack /\
    EL (LENGTH a.po_stack - d') tokens = tagv0 /\
    FLOOKUP (ptr_owner_view d' a).cf_state.vs_allocas tagv1 = SOME (b,sz)` by
    (qpat_assum `!w. FLOOKUP a.po_prov w = SOME (b,sz) ==> _`
       (qspec_then `v` mp_tac) >> simp[]) >>
  `b <= b /\ b < b + sz` by decide_tac >>
  `d = d' /\ tagu1 = tagv1` by
    (mp_tac (Q.INST [`obs` |-> `a`, `e` |-> `d'`, `aid` |-> `tagu1`,
      `aid'` |-> `tagv1`, `b'` |-> `b`, `sz'` |-> `sz`, `x` |-> `b`]
      ptr_owner_overlap_unique) >> simp[]) >>
  gvs[]
QED

Theorem ptr_decode_lookup_transport:
  ptr_ledger_erases floor births TG a.po_prov /\
  ptr_mixed_vars births positions TG a.po_taint a.po_fn at.po_fn a.po_state at.po_state /\
  ~retpc_var a.po_fn v ==>
  (op_taint a.po_taint (Var v) = {} ==>
   lookup_var v at.po_state =
     OPTION_MAP (reloc_var_val a.po_prov
       (\w. case FLOOKUP TG w of
           NONE => FST (THE (FLOOKUP a.po_prov w))
         | SOME (_,aid) => case FLOOKUP positions (Allocation aid) of
             NONE => FST (THE (FLOOKUP a.po_prov w))
           | SOME (p,n) => if n = SND (THE (FLOOKUP a.po_prov w))
                          then p else FST (THE (FLOOKUP a.po_prov w))) v)
       (lookup_var v a.po_state)) /\
  (IS_SOME (lookup_var v a.po_state) ==> IS_SOME (lookup_var v at.po_state))
Proof
  strip_tac >>
  drule_all ptr_mixed_vars_lookup >> strip_tac >>
  Cases_on `lookup_var v a.po_state` >> Cases_on `lookup_var v at.po_state` >>
  gvs[ptr_lookup_transport_def] >>
  Cases_on `FLOOKUP TG v`
  >- (Cases_on `FLOOKUP a.po_prov v`
      >- (gvs[reloc_var_val_def] >> strip_tac >>
          fs[ptr_value_transport_scalar_empty]) >>
      rename1 `FLOOKUP a.po_prov v = SOME site` >> PairCases_on `site` >>
      gvs[reloc_var_val_def, wordsTheory.WORD_ADD_SUB] >>
      strip_tac >> fs[ptr_value_transport_scalar_empty]) >>
  rename1 `FLOOKUP TG v = SOME tag` >> PairCases_on `tag` >>
  qpat_assum `ptr_ledger_erases _ _ _ _`
    (assume_tac o Q.SPEC `v` o CONJUNCT1 o REWRITE_RULE [ptr_ledger_erases_def]) >>
  gvs[ptr_owner_erases_def, ptr_value_transport_def, reloc_var_val_def,
      wordsTheory.WORD_ADD_SUB] >>
  pure_once_rewrite_tac[wordsTheory.WORD_ADD_COMM] >>
  simp[wordsTheory.WORD_ADD_SUB_ASSOC]
QED

Theorem ptr_decode_relocation_witness:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\ o1_ctx_shape C /\
  callee_first names C.ctx_functions /\
  ptr_stage_placements C' positions /\ max_live_eom C' = SOME eom /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  ptr_ledger_erases floor births TG a.po_prov /\
  ptr_paired_sample positions a at (tokens,registry,births,PT,TG,saved,entries) /\
  (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
      0 < sz ==> FLOOKUP TG u = FLOOKUP TG v) ==>
  ?move.
    (!v. FLOOKUP TG v = NONE ==> move v = FST (THE (FLOOKUP a.po_prov v))) /\
    (!v. ~retpc_var a.po_fn v ==> ~retpc_var at.po_fn v) /\
    (!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
      (move v = b \/ move v + sz < dimword (:256)) /\
      (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)) /\
    (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
      0 < sz ==> move u = move v) /\
    (!v. ~retpc_var a.po_fn v /\ op_taint a.po_taint (Var v) = {} ==>
      lookup_var v at.po_state =
        OPTION_MAP (reloc_var_val a.po_prov move v) (lookup_var v a.po_state)) /\
    (!v. ~retpc_var a.po_fn v /\ IS_SOME (lookup_var v a.po_state) ==>
      IS_SOME (lookup_var v at.po_state)) /\
    at.po_state.vs_labels = a.po_state.vs_labels /\
    at.po_state.vs_call_ctx = a.po_state.vs_call_ctx /\
    at.po_state.vs_returndata = a.po_state.vs_returndata /\
    at.po_state.vs_code = a.po_state.vs_code /\
    at.po_state.vs_data_section = a.po_state.vs_data_section
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `move = \v. case FLOOKUP TG v of
    NONE => FST (THE (FLOOKUP a.po_prov v))
  | SOME (_,aid) => case FLOOKUP positions (Allocation aid) of
      NONE => FST (THE (FLOOKUP a.po_prov v))
    | SOME (p,n) => if n = SND (THE (FLOOKUP a.po_prov v))
                   then p else FST (THE (FLOOKUP a.po_prov v))` >>
  qexists_tac `move` >>
  `!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
    (move v = b \/ move v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)` by
    (rpt gen_tac >> strip_tac >>
     Cases_on `FLOOKUP TG v` >- simp[Abbr `move`, Excl "EXP"] >>
     rename1 `FLOOKUP TG v = SOME tag` >> PairCases_on `tag` >>
     Cases_on `FLOOKUP positions (Allocation tag1)` >- simp[Abbr `move`, Excl "EXP"] >>
     rename1 `FLOOKUP positions (Allocation tag1) = SOME slot` >> PairCases_on `slot` >>
     Cases_on `slot1 = sz` >- (
       gvs[] >>
       drule_all ptr_stage_placements_endpoint_bound >> strip_tac >>
       drule_all ptr_stage_placements_strict_bound >> strip_tac >>
       simp[Abbr `move`] >> decide_tac) >>
     simp[Abbr `move`, Excl "EXP"]) >>
  `!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> move u = move v` by
    (rpt strip_tac >>
     `FLOOKUP TG u = FLOOKUP TG v` by metis_tac[] >>
     simp[Abbr `move`] >> pop_assum (SUBST1_TAC o SYM) >> simp[]) >>
  `!v. FLOOKUP TG v = NONE ==> move v = FST (THE (FLOOKUP a.po_prov v))` by
    simp[Abbr `move`] >>
  fs[ptr_paired_sample_def] >>
  `!v. ~retpc_var a.po_fn v ==> ~retpc_var at.po_fn v` by
    fs[concretizePtrOpaqueRetpcTheory.ptr_mixed_vars_def] >>
  `!v. ~retpc_var a.po_fn v ==>
    (op_taint a.po_taint (Var v) = {} ==>
     lookup_var v at.po_state = OPTION_MAP (reloc_var_val a.po_prov move v)
       (lookup_var v a.po_state)) /\
    (IS_SOME (lookup_var v a.po_state) ==> IS_SOME (lookup_var v at.po_state))` by
    (rpt gen_tac >> strip_tac >> drule_all ptr_decode_lookup_transport >>
     simp[Abbr `move`]) >>
  `at.po_state.vs_labels = a.po_state.vs_labels /\
   at.po_state.vs_call_ctx = a.po_state.vs_call_ctx /\
   at.po_state.vs_returndata = a.po_state.vs_returndata /\
   at.po_state.vs_code = a.po_state.vs_code /\
   at.po_state.vs_data_section = a.po_state.vs_data_section` by
    metis_tac[ptr_history_content_labels, ptr_history_content_call_ctx,
      ptr_history_content_returndata, ptr_history_content_code,
      ptr_history_content_data_section] >>
  simp[Excl "EXP"] >> metis_tac[]
QED

Theorem ptr_decode_same_tag_upto[local]:
  ptr_source_ownership vs C h a tokens registry births PT TG saved /\
  ptr_ledger_erases (dyn_floor C vs) births TG a.po_prov /\
  ptr_observation_reachable vs C a /\
  ptr_discipline_upto lo n C vs /\ alloca_frontier_upto n C vs /\
  vs.vs_allocas = FEMPTY /\ gas_cut n vs a.po_state /\
  FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
  0 < sz ==> FLOOKUP TG u = FLOOKUP TG v
Proof
  strip_tac >>
  `!w. FLOOKUP a.po_prov w = SOME (b,sz) ==>
    (FLOOKUP TG w = NONE ==> dyn_floor C vs <= b) /\
    (!token aid. FLOOKUP TG w = SOME (token,aid) ==>
      ?d. d <= LENGTH a.po_stack /\
        EL (LENGTH a.po_stack - d) tokens = token /\
        FLOOKUP (ptr_owner_view d a).cf_state.vs_allocas aid = SOME (b,sz))` by
    (rpt strip_tac
     >- (qpat_assum `ptr_ledger_erases _ _ _ _`
           (mp_tac o Q.SPEC `w` o CONJUNCT1 o REWRITE_RULE [ptr_ledger_erases_def]) >>
         simp[ptr_owner_erases_def]) >>
     `FLOOKUP births (token,aid) = SOME (b,sz)` by
       (qpat_assum `ptr_ledger_erases _ _ _ _`
          (mp_tac o Q.SPEC `w` o CONJUNCT1 o REWRITE_RULE [ptr_ledger_erases_def]) >>
        simp[ptr_owner_erases_def]) >>
     drule_all ptr_live_birth_owner_cache >> strip_tac >>
     qexists_tac `d` >> simp[]) >>
  `!w. FLOOKUP a.po_prov w = SOME (b,sz) /\ IS_SOME (FLOOKUP TG w) ==>
    b + sz <= dyn_floor C vs` by
    (rpt strip_tac >>
     Cases_on `FLOOKUP TG w` >> fs[] >>
     PairCases_on `x` >>
     qpat_assum `!w. FLOOKUP a.po_prov w = SOME (b,sz) ==> _`
       (qspec_then `w` mp_tac) >>
     simp[] >> strip_tac >>
     drule_all ptr_cut_owner_below_floor >> simp[]) >>
  `ptr_active_alloc_geometry (a.po_state :: MAP (\f. f.cf_state) a.po_stack)` by
    (fs[ptr_observation_reachable_def] >> metis_tac[ptr_frame_alloc_geometry]) >>
  mp_tac (Q.INST [`floor` |-> `dyn_floor C vs`, `a` |-> `a`, `TG` |-> `TG`,
    `tokens` |-> `tokens`, `b` |-> `b`, `sz` |-> `sz`, `u` |-> `u`, `v` |-> `v`]
    (INST_TYPE [alpha |-> ``:num``] ptr_decode_same_tag_from_layout)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

Theorem ptr_paired_decode_relocation_upto:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  ptr_discipline_upto lo n C vs /\ alloca_frontier_upto n C vs /\
  gas_cut n vs at.po_state /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
  ?bb bbt move.
    ptr_paired_cursor lp a at /\
    active_inst a.po_fn a.po_inst a.po_state /\
    (!v. FLOOKUP TG v = NONE ==> move v = FST (THE (FLOOKUP a.po_prov v))) /\
    (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
      0 < sz ==> FLOOKUP TG u = FLOOKUP TG v) /\
    (!v. ~retpc_var a.po_fn v ==> ~retpc_var at.po_fn v) /\
    lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
    lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bbt /\
    get_instruction bb a.po_state.vs_inst_idx = SOME a.po_inst /\
    (!prefix tail. DROP a.po_state.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
      EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
                  pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) prefix ==>
      ?tail'. DROP at.po_state.vs_inst_idx bbt.bb_instructions = prefix ++ tail') /\
    (!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
      (move v = b \/ move v + sz < dimword (:256)) /\
      (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)) /\
    (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
      0 < sz ==> move u = move v) /\
    (!v. ~retpc_var a.po_fn v /\ op_taint a.po_taint (Var v) = {} ==>
      lookup_var v at.po_state =
        OPTION_MAP (reloc_var_val a.po_prov move v) (lookup_var v a.po_state)) /\
    (!v. ~retpc_var a.po_fn v /\ IS_SOME (lookup_var v a.po_state) ==>
      IS_SOME (lookup_var v at.po_state)) /\
    at.po_state.vs_labels = a.po_state.vs_labels /\
    at.po_state.vs_call_ctx = a.po_state.vs_call_ctx /\
    at.po_state.vs_returndata = a.po_state.vs_returndata /\
    at.po_state.vs_code = a.po_state.vs_code /\
    at.po_state.vs_data_section = a.po_state.vs_data_section
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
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
  drule_all ptr_decode_cursor_prefix >> strip_tac >>
  `EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions` by
    metis_tac[o1_ctx_shape_instructions_wf] >>
  `a.po_state.vs_gas_readings = at.po_state.vs_gas_readings` by
    (fs[ptr_paired_sample_def] >>
     drule ptr_history_content_control >>
     simp[ptr_taint_control_def, concretizePtrOpaqueRetpcTheory.ptr_core_shared_def, ptr_shared_fields_def]) >>
  `gas_cut n vs a.po_state` by fs[gas_cut_def] >>
  `vs.vs_allocas = FEMPTY` by fs[unitTransformDefsTheory.o1_initial_state_ok_def] >>
  drule_all ptr_source_ownership_erases_upto >> strip_tac >>
  `!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> FLOOKUP TG u = FLOOKUP TG v` by
    (rpt strip_tac >> irule ptr_decode_same_tag_upto >> rpt (goal_assum (drule_at Any))) >>
  drule_all ptr_decode_relocation_witness >> strip_tac >>
  qexistsl_tac [`bb`, `bbt`, `move`] >>
  simp[Excl "EXP"]
QED

Theorem ptr_paired_decode_layout_witness:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
  ?bb bbt move.
    ptr_paired_cursor lp a at /\
    active_inst a.po_fn a.po_inst a.po_state /\
    lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
    lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bbt /\
    get_instruction bb a.po_state.vs_inst_idx = SOME a.po_inst /\
    (!prefix tail. DROP a.po_state.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
      EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
                  pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) prefix ==>
      ?tail'. DROP at.po_state.vs_inst_idx bbt.bb_instructions = prefix ++ tail') /\
    (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
      0 < sz ==> FLOOKUP TG u = FLOOKUP TG v) /\
    (!v. FLOOKUP TG v = NONE ==> move v = FST (THE (FLOOKUP a.po_prov v))) /\
    (!v. ~retpc_var a.po_fn v ==> ~retpc_var at.po_fn v) /\
    (!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
      (move v = b \/ move v + sz < dimword (:256)) /\
      (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)) /\
    (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
      0 < sz ==> move u = move v) /\
    (!v. ~retpc_var a.po_fn v /\ op_taint a.po_taint (Var v) = {} ==>
      lookup_var v at.po_state =
        OPTION_MAP (reloc_var_val a.po_prov move v) (lookup_var v a.po_state)) /\
    (!v. ~retpc_var a.po_fn v /\ IS_SOME (lookup_var v a.po_state) ==>
      IS_SOME (lookup_var v at.po_state)) /\
    at.po_state.vs_labels = a.po_state.vs_labels /\
    at.po_state.vs_call_ctx = a.po_state.vs_call_ctx /\
    at.po_state.vs_returndata = a.po_state.vs_returndata /\
    at.po_state.vs_code = a.po_state.vs_code /\
    at.po_state.vs_data_section = a.po_state.vs_data_section
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY wf_function C.ctx_functions` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `ptr_discipline_upto lo (SUC (LENGTH vs.vs_gas_readings)) C vs /\
    alloca_frontier_upto (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    metis_tac[ptr_discipline_upto_whole, mem_inv_raw_alloca_frontier_upto] >>
  mp_tac (Q.INST [`n` |-> `SUC (LENGTH vs.vs_gas_readings)`]
    ptr_paired_decode_relocation_upto) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`bb`, `bbt`, `move`] strip_assume_tac) >>
  qexistsl_tac [`bb`, `bbt`, `move`] >> simp[Excl "EXP"]
QED

Theorem ptr_decode_cursor_location[local]:
  ptr_paired_cursor lp a at /\
  active_inst a.po_fn a.po_inst a.po_state /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
  lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bbt ==>
  ?indices. ptr_ledger_block_alignment (lp a.po_fn)
      bb.bb_instructions bbt.bb_instructions indices /\
    a.po_state.vs_inst_idx = EL at.po_state.vs_inst_idx indices /\
    at.po_state.vs_inst_idx < LENGTH indices /\
    get_instruction bbt at.po_state.vs_inst_idx = SOME a.po_inst /\
    at.po_inst = a.po_inst
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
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
  qexists_tac `indices` >> simp[get_instruction_def]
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
  drule_all ptr_decode_cursor_location >>
  disch_then (qx_choose_then `indices` strip_assume_tac) >>
  `at.po_state.vs_inst_idx < LENGTH bbt.bb_instructions /\
   EL at.po_state.vs_inst_idx bbt.bb_instructions = a.po_inst` by fs[get_instruction_def] >>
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
        (mp_tac (Q.INST [`positions` |-> `lp a.po_fn`, `src` |-> `bb.bb_instructions`,
           `tgt` |-> `bbt.bb_instructions`, `indices` |-> `indices`,
           `k` |-> `a.po_state.vs_inst_idx`, `kt` |-> `at.po_state.vs_inst_idx`,
           `m` |-> `m`] concretize_read_window_anchored_offset) >>
         impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
           (sym_tac >> first_assum ACCEPT_TAC))) >>
         disch_then ACCEPT_TAC) >>
      qexistsl_tac [`at.po_state.vs_inst_idx + (m - a.po_state.vs_inst_idx)`,`t'`,`out`] >>
      qpat_assum `EL at.po_state.vs_inst_idx bbt.bb_instructions = a.po_inst` SUBST1_TAC >>
      simp[] >>
      qpat_assum `a.po_state.vs_inst_idx = EL _ indices`
        (pure_once_rewrite_tac o single o SYM) >>
      qpat_assum `DROP (SUC t.vs_inst_idx) bt.bb_instructions = _`
        (pure_once_rewrite_tac o single o SYM) >>
      first_assum ACCEPT_TAC) >>
  `~MEM a.po_inst.inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[MEM] >>
  mp_tac (Q.INST [`s` |-> `a.po_state`, `fn` |-> `a.po_fn`,
        `G` |-> `a.po_prov`, `tn` |-> `a.po_taint`, `reloc` |-> `move`,
        `inst` |-> `a.po_inst`, `bb'` |-> `bt`]
        decode_stop_relocated_pure_run) >>
  (impl_tac >- simp[]) >>
  simp[Abbr `bt`, rich_listTheory.DROP_APPEND]
QED

Theorem ptr_decode_cursor_relocated_read:
    ptr_paired_cursor lp a at /\
    lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
    lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bbt /\
    get_instruction bb a.po_state.vs_inst_idx = SOME a.po_inst /\
    (!prefix tail. DROP a.po_state.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
      EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
                  pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) prefix ==>
      ?tail'. DROP at.po_state.vs_inst_idx bbt.bb_instructions = prefix ++ tail') /\
    (!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
      (move v = b \/ move v + sz < dimword (:256)) /\
      (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)) /\
    (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
      0 < sz ==> move u = move v) /\
    (!v. ~retpc_var a.po_fn v /\ op_taint a.po_taint (Var v) = {} ==>
      lookup_var v at.po_state =
        OPTION_MAP (reloc_var_val a.po_prov move v) (lookup_var v a.po_state)) /\
    (!v. ~retpc_var a.po_fn v /\ IS_SOME (lookup_var v a.po_state) ==>
      IS_SOME (lookup_var v at.po_state)) /\
    at.po_state.vs_labels = a.po_state.vs_labels /\
    at.po_state.vs_call_ctx = a.po_state.vs_call_ctx /\
    at.po_state.vs_returndata = a.po_state.vs_returndata /\
    at.po_state.vs_code = a.po_state.vs_code /\
    at.po_state.vs_data_section = a.po_state.vs_data_section /\
    decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
    MEM a.po_inst.inst_opcode [MLOAD; ILOAD; SHA3] ==>
    decode_read_at at.po_fn at.po_inst at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (irule contextCodegenRelPropsTheory.lookup_instruction_active >> metis_tac[]) >>
  drule_all ptr_decode_cursor_location >> strip_tac >>
  `decode_abort_prefix_at bbt at.po_state` by
    (mp_tac (Q.INST [`t` |-> `at.po_state`] ptr_decode_relocated_aligned_run) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     rewrite_tac[decode_abort_prefix_at_def]) >>
  drule_all decode_read_at_lookup >> simp[]
QED

Theorem ptr_paired_decode_cursor_read_upto:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  ptr_discipline_upto lo n C vs /\ alloca_frontier_upto n C vs /\
  gas_cut n vs at.po_state /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  MEM a.po_inst.inst_opcode [MLOAD; ILOAD; SHA3] ==>
  decode_read_at at.po_fn at.po_inst at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ptr_paired_decode_relocation_upto >>
  disch_then (qx_choosel_then [`bb`, `bbt`, `move`]
    (map_every assume_tac o CONJUNCTS)) >>
  drule_all ptr_decode_cursor_relocated_read >> simp[]
QED

Theorem ptr_paired_decode_cursor_abort_prefix_upto:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  ptr_discipline_upto lo n C vs /\ alloca_frontier_upto n C vs /\
  gas_cut n vs at.po_state /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
  in_decode_abort_prefix at.po_fn at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ptr_paired_decode_relocation_upto >>
  disch_then (qx_choosel_then [`bb`, `bbt`, `move`]
    (map_every assume_tac o CONJUNCTS)) >>
  `decode_abort_prefix_at bbt at.po_state` by
    (mp_tac (Q.INST [`t` |-> `at.po_state`] ptr_decode_relocated_aligned_run) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     rewrite_tac[decode_abort_prefix_at_def]) >>
  simp[in_decode_abort_prefix_def] >> metis_tac[]
QED

Theorem ptr_decode_cut_whole[local]:
  o1_ctx_shape C /\ mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs ==>
  ptr_discipline_upto lo (SUC (LENGTH vs.vs_gas_readings)) C vs /\
  alloca_frontier_upto (SUC (LENGTH vs.vs_gas_readings)) C vs /\
  gas_cut (SUC (LENGTH vs.vs_gas_readings)) vs t
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >> metis_tac[]) >>
  simp[gas_cut_whole] >>
  metis_tac[ptr_discipline_upto_whole, mem_inv_raw_alloca_frontier_upto]
QED

Theorem ptr_paired_decode_cursor_read:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  MEM a.po_inst.inst_opcode [MLOAD; ILOAD; SHA3] ==>
  decode_read_at at.po_fn at.po_inst at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ptr_decode_cut_whole >> disch_then (qspec_then `at.po_state` strip_assume_tac) >>
  drule_all ptr_paired_decode_cursor_read_upto >> simp[]
QED

Theorem ptr_paired_decode_cursor_abort_prefix:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
  in_decode_abort_prefix at.po_fn at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ptr_decode_cut_whole >> disch_then (qspec_then `at.po_state` strip_assume_tac) >>
  drule_all ptr_paired_decode_cursor_abort_prefix_upto >> simp[]
QED
