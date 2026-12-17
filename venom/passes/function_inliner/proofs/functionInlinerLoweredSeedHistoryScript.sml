Theory functionInlinerLoweredSeedHistory
Ancestors
  runtimeDynamicPeakMemory vyperCompiler compileUnit
  vyperLoweringCorrect deployUnitProducers linkedRawUnitShape
  loweringCallBudgetHistory loweringBudgetDallocaWindows dretDesugarDefs
  venomInst venomState list arithmetic words
  functionInlinerScopedRoom[qualified] functionInlinerBlueprintSuffix[qualified]
  loweringBudgetPathDeterminism[qualified] loweringBudgetStoreRecorder[qualified]
  runtimePeakMemoryCode[qualified] dallocaCreateGeometry[qualified]
  decodeAbortDefs[qualified] fragExec[qualified] rich_list[qualified]

Theorem inl_lowered_units_no_dret:
  (lower_vyper_runtime_unit source_tops rpolicy = SOME unit \/
   lower_vyper_deploy_unit source_tops rpolicy runtime_bc = SOME unit \/
   lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit \/
   lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc = SOME unit) ==>
  EVERY no_dret unit.cu_context.ctx_functions
Proof
  strip_tac >>
  `lowering_context_ok unit.cu_context` by
    metis_tac[lower_vyper_runtime_unit_context_entry,
              lower_vyper_deploy_unit_context_ok,
              lower_vyper_runtime_unit_raw_shape_mods,
              lower_vyper_deploy_unit_raw_shape_mods] >>
  simp[EVERY_MEM, no_dret_def] >> metis_tac[raw_context_no_dret]
QED

Theorem inl_completed_history_room:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  root.bp_stack = [] /\
  root.bp_state.vs_fmp = root.bp_state.vs_initial_fmp /\
  w2n root.bp_state.vs_initial_fmp + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
  LENGTH root.bp_state.vs_call_ctx.cc_calldata < 2 ** 64 /\
  LENGTH root.bp_state.vs_outcomes < 2 ** 64 /\
  lower_history_pairs h pair /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==> pair a < LENGTH h) /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) /\
      lower_event_consumes (EL (pair a) h) ==>
    ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post) /\
  MEM root.bp_fn ctx.ctx_functions /\ EVERY no_dret ctx.ctx_functions ==>
  w2n q.bp_state.vs_fmp < 2 ** 254
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `w2n root.bp_state.vs_initial_fmp < 2 ** 254` by (fs[] >> decide_tac) >>
  `!fn i. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==> i.inst_opcode <> DRET` by
    (fs[EVERY_MEM, no_dret_def] >> metis_tac[]) >>
  mp_tac lower_budget_path_completed_peak >> asm_rewrite_tac[] >>
  strip_tac >> irule LESS_EQ_LESS_TRANS >>
  qexists_tac `w2n root.bp_state.vs_initial_fmp + 2 ** 64 * 2 ** 64` >>
  asm_rewrite_tac[] >>
  irule LESS_EQ_LESS_TRANS >>
  qexists_tac `w2n root.bp_state.vs_initial_fmp + (2 ** 64 * 2 ** 64 + 2 ** 128)` >>
  asm_rewrite_tac[] >> simp[]
QED

Theorem inl_lowered_completed_history_room:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  root.bp_stack = [] /\
  root.bp_state.vs_fmp = root.bp_state.vs_initial_fmp /\
  w2n root.bp_state.vs_initial_fmp + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
  LENGTH root.bp_state.vs_call_ctx.cc_calldata < 2 ** 64 /\
  LENGTH root.bp_state.vs_outcomes < 2 ** 64 /\
  lower_history_pairs h pair /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==> pair a < LENGTH h) /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) /\
      lower_event_consumes (EL (pair a) h) ==>
    ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post) /\
  MEM root.bp_fn ctx.ctx_functions /\ lowering_context_ok ctx ==>
  w2n q.bp_state.vs_fmp < 2 ** 254
Proof
  strip_tac >>
  `EVERY no_dret ctx.ctx_functions` by
    (simp[EVERY_MEM, no_dret_def] >> metis_tac[raw_context_no_dret]) >>
  drule_all inl_completed_history_room >> simp[]
QED

Theorem inl_recorded_dalloca_room:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  root.bp_stack = [] /\
  root.bp_state.vs_fmp = root.bp_state.vs_initial_fmp /\
  w2n root.bp_state.vs_initial_fmp + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
  LENGTH root.bp_state.vs_call_ctx.cc_calldata < 2 ** 64 /\
  LENGTH root.bp_state.vs_outcomes < 2 ** 64 /\
  MEM root.bp_fn ctx.ctx_functions /\ EVERY no_dret ctx.ctx_functions /\
  active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
    lower_history_window h q a) /\
  (!r. r < LENGTH h /\ lower_event_sets_fmp (EL r h) ==>
    ?a. lower_history_restored h a r) ==>
  w2n q.bp_state.vs_fmp < 2 ** 254
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all lower_history_pairs_from_recorded_windows >> strip_tac >>
  `!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==> pair a < LENGTH h` by
    metis_tac[lower_history_current_def] >>
  `!a. a < LENGTH h /\ lower_event_allocates (EL a h) /\
      lower_event_consumes (EL (pair a) h) ==>
    ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post` by metis_tac[] >>
  drule_all inl_completed_history_room >> simp[]
QED

Triviality inl_ordinary_alloc_window_effect:
  raw_call_dalloca_window fn i s \/
  runtimePeakMemoryCode$create_copy_dalloca_window fn i s \/
  dallocaCreateGeometry$create_blueprint_dalloca_window fn i s ==>
  ?bb steps effect suffix.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    DROP s.vs_inst_idx bb.bb_instructions = steps ++ effect :: suffix /\
    steps <> [] /\
    EVERY (\j. ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
               j.inst_opcode <> ASSERT) steps /\
    MEM effect.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]
Proof
  disch_then (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN assume_tac))
  >- (qpat_x_assum `raw_call_dalloca_window _ _ _`
        (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [raw_call_dalloca_window_def]) >>
      drule fragExecTheory.DROP_EQ_CONS >> strip_tac >>
      qexistsl_tac [`bb`, `[i; mk_inst copy_id CALLDATACOPY [Var y; Lit 0w; Var x] []]`,
                    `call`, `rest`] >>
      fs[mk_inst_def, is_terminator_def])
  >- (qpat_x_assum `create_copy_dalloca_window _ _ _`
        (strip_assume_tac o PURE_REWRITE_RULE
          [runtimePeakMemoryCodeTheory.create_copy_dalloca_window_def]) >>
      drule runtimePeakMemoryCodeTheory.create_copy_dalloca_chunk_parts >>
      strip_tac >>
      `i = alloc` by gvs[EL_APPEND_EQN] >>
      `DROP 6 chunk = middle ++ [effect]` by
        (`chunk = (prologue ++ [alloc]) ++ (middle ++ [effect])` by simp[APPEND_ASSOC] >>
         `LENGTH (prologue ++ [alloc]) = 6` by simp[] >>
         pop_assum (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
         pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
         REWRITE_TAC [rich_listTheory.DROP_LENGTH_APPEND]) >>
      drule runtimePeakMemoryCodeTheory.create_copy_dalloca_chunk_opcodes >>
      strip_tac >>
      rename1 `MAP _ chunk = [EXTCODESIZE; ASSERT; SHL; OR; ADD; DALLOCA;
                              MSTORE; ADD; EXTCODECOPY; ADD; ADD; create_op]` >>
      `MAP (\j. j.inst_opcode) (middle ++ [effect]) =
       [MSTORE; ADD; EXTCODECOPY; ADD; ADD; create_op]` by
        (qpat_assum `DROP 6 chunk = _` (fn th => REWRITE_TAC [GSYM th]) >>
         simp[MAP_DROP, DROP_def]) >>
      `EVERY (\j. j.inst_opcode <> ASSERT) middle` by
        (qpat_assum `MAP _ (middle ++ [effect]) = _`
           (mp_tac o AP_TERM ``EVERY (\opc:opcode. opc <> ASSERT)``) >>
         fs[EVERY_MAP, EVERY_APPEND]) >>
      `DROP s.vs_inst_idx bb.bb_instructions = i :: (middle ++ effect :: suffix)` by
        (`bb.bb_instructions = (prefix ++ prologue) ++ (i :: (middle ++ effect :: suffix))` by
           simp[APPEND_ASSOC] >>
         `s.vs_inst_idx = LENGTH (prefix ++ prologue)` by simp[] >>
         pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
         pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
         REWRITE_TAC [rich_listTheory.DROP_LENGTH_APPEND]) >>
      qexistsl_tac [`bb`, `i :: middle`, `effect`, `suffix`] >>
      fs[EVERY_MEM, is_terminator_def] >> metis_tac[])
  >- (drule dallocaCreateGeometryTheory.create_blueprint_dalloca_window_parts >>
      strip_tac >> drule_all functionInlinerBlueprintSuffixTheory.inl_blueprint_chunk_middle >>
      strip_tac >>
      qexistsl_tac [`bb`, `i :: middle`, `effect`, `suffix`] >>
      simp[is_terminator_def] >>
      fs[EVERY_MEM] >> rpt strip_tac >>
      qpat_assum `!j. MEM j middle ==> _ = EXTCODECOPY \/ _ = ADD \/ _ = MCOPY` drule >>
      simp[is_terminator_def])
QED

Triviality inl_decoder_position_past_effect:
  inl_room_decoder_position fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  DROP start bb.bb_instructions = steps ++ effect :: suffix /\
  start <= s.vs_inst_idx /\
  EVERY (\j. j.inst_opcode <> ASSERT) steps /\
  MEM effect.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] ==>
  start + LENGTH steps < s.vs_inst_idx
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `inl_room_decoder_position _ _`
    (strip_assume_tac o REWRITE_RULE
      [functionInlinerRestoreContractTheory.inl_room_decoder_position_def]) >>
  gvs[] >>
  qabbrev_tac `end_idx = start + LENGTH steps` >>
  `end_idx < LENGTH bb.bb_instructions` by
    (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[Abbr `end_idx`] >> decide_tac) >>
  `EL end_idx bb.bb_instructions = effect` by
    (qpat_assum `DROP _ _ = _`
       (mp_tac o AP_TERM ``EL (LENGTH (steps : instruction list)) : instruction list -> instruction``) >>
     fs[EL_DROP, EL_APPEND_EQN, Abbr `end_idx`, ADD_COMM]) >>
  `end_idx <= m` by
    (CCONTR_TAC >>
     qabbrev_tac `k = m - start` >>
     `k < LENGTH steps /\ k + start = m` by (fs[Abbr `k`, Abbr `end_idx`] >> decide_tac) >>
     `EL m bb.bb_instructions = EL k steps` by
       (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM ``EL (k:num) : instruction list -> instruction``) >>
        simp[EL_DROP, EL_APPEND_EQN]) >>
     fs[EVERY_EL] >>
     qpat_assum `!n. n < LENGTH steps ==> (EL n steps).inst_opcode <> ASSERT`
       (qspec_then `k` (fn th => qpat_assum `k < LENGTH steps` (assume_tac o MATCH_MP th))) >>
     metis_tac[]) >>
  Cases_on `end_idx = m` >- gvs[] >>
  CCONTR_TAC >>
  qpat_x_assum `!k. _ ==> _` (qspec_then `end_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  fs[decodeAbortDefsTheory.pure_decode_opcode_def,
     decodeAbortDefsTheory.operand_only_opcode_def]
QED

Triviality inl_recorded_window_effect:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  lower_budget_path F (D,lo,explicit,ctx) root (TAKE a h) m p /\
  a < LENGTH h /\ ALL_DISTINCT (fn_labels p.bp_fn) /\
  lookup_block p.bp_state.vs_current_bb p.bp_fn.fn_blocks = SOME bb /\
  DROP p.bp_state.vs_inst_idx bb.bb_instructions = steps ++ effect :: suffix /\
  EVERY (\j. ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
             j.inst_opcode <> ASSERT) steps /\
  MEM effect.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  inl_room_decoder_position q.bp_fn q.bp_state ==>
  a + LENGTH steps < LENGTH h /\ lower_event_consumes (EL (a + LENGTH steps) h)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY (\j. ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE) steps` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  Cases_on `a + LENGTH steps < LENGTH h`
  >- (mp_tac (Q.INST [`last` |-> `q`]
        (Q.SPECL [`steps ++ [effect]`, `a`, `m`, `p`] lower_budget_run_window)) >>
      impl_tac
      >- (simp[APPEND_ASSOC, rich_listTheory.IS_PREFIX_APPEND] >>
          fs[EVERY_MEM, is_terminator_def] >> decide_tac) >>
      strip_tac >>
      qpat_x_assum `!j. j < _ ==> _` (qspec_then `LENGTH steps` mp_tac) >>
      simp[EL_APPEND_EQN, lower_event_consumes_def] >> strip_tac >>
      simp[lower_event_consumes_def]) >>
  qabbrev_tac `k = LENGTH h - a` >>
  `k <= LENGTH steps /\ a + k = LENGTH h` by (fs[Abbr `k`] >> decide_tac) >>
  mp_tac (Q.INST [`last` |-> `q`]
    (Q.SPECL [`TAKE k steps`, `a`, `m`, `p`] lower_budget_run_window)) >>
  impl_tac
  >- (simp[rich_listTheory.EVERY_TAKE, rich_listTheory.IS_PREFIX_EQ_TAKE'] >>
      qexists_tac `k` >> simp[TAKE_APPEND1]) >>
  strip_tac >>
  rename1 `final_point.bp_state = _ with vs_inst_idx := _` >>
  gvs[LENGTH_TAKE] >>
  `final_point = q` by
    metis_tac[loweringBudgetStoreRecorderTheory.lower_budget_path_history_unique] >>
  gvs[] >>
  mp_tac (Q.INST [`fn` |-> `p.bp_fn`, `s` |-> `final_point.bp_state`,
                  `start` |-> `p.bp_state.vs_inst_idx`]
    inl_decoder_position_past_effect) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Triviality inl_decoder_cut_allocation_finished:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  root.bp_stack = [] /\ MEM root.bp_fn ctx.ctx_functions /\
  EVERY (\fn. ALL_DISTINCT (fn_labels fn)) ctx.ctx_functions /\
  inl_room_decoder_position q.bp_fn q.bp_state /\
  a < LENGTH h /\ EL a h = BudgetStep a p i fuel (OK post) next /\
  (raw_call_dalloca_window p.bp_fn i p.bp_state \/
   runtimePeakMemoryCode$create_copy_dalloca_window p.bp_fn i p.bp_state \/
   dallocaCreateGeometry$create_blueprint_dalloca_window p.bp_fn i p.bp_state \/
   ?r. lower_history_restored h a r) ==>
  ?b. a < b /\ b < LENGTH h /\
      (lower_event_consumes (EL b h) \/ lower_event_sets_fmp (EL b h))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `?r. lower_history_restored h a r`
  >- (fs[lower_history_restored_def] >> qexists_tac `r` >>
      simp[lower_event_sets_fmp_def]) >>
  mp_tac (Q.INST [`fn` |-> `p.bp_fn`, `s` |-> `p.bp_state`]
    inl_ordinary_alloc_window_effect) >>
  impl_tac >- metis_tac[] >>
  strip_tac >>
  drule_all lower_budget_path_at_base_step >> strip_tac >>
  `MEM p.bp_fn ctx.ctx_functions` by
    metis_tac[loweringBudgetPathDeterminismTheory.lower_budget_path_current_fn_mem] >>
  `ALL_DISTINCT (fn_labels p.bp_fn)` by fs[EVERY_MEM] >>
  drule_all inl_recorded_window_effect >> strip_tac >>
  qexists_tac `a + LENGTH steps` >> Cases_on `steps` >> fs[]
QED

Theorem inl_recorded_outside_decoder_room:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  root.bp_stack = [] /\
  root.bp_state.vs_fmp = root.bp_state.vs_initial_fmp /\
  w2n root.bp_state.vs_initial_fmp + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
  LENGTH root.bp_state.vs_call_ctx.cc_calldata < 2 ** 64 /\
  LENGTH root.bp_state.vs_outcomes < 2 ** 64 /\
  MEM root.bp_fn ctx.ctx_functions /\ EVERY no_dret ctx.ctx_functions /\
  EVERY (\fn. ALL_DISTINCT (fn_labels fn)) ctx.ctx_functions /\
  inl_room_decoder_position q.bp_fn q.bp_state /\
  lower_history_pairs h pair /\
  (!a p i fuel post next.
    a < LENGTH h /\ lower_event_allocates (EL a h) /\
    EL a h = BudgetStep a p i fuel (OK post) next ==>
    raw_call_dalloca_window p.bp_fn i p.bp_state \/
    create_copy_dalloca_window p.bp_fn i p.bp_state \/
    create_blueprint_dalloca_window p.bp_fn i p.bp_state \/
    (extend_dalloca_window p.bp_fn i p.bp_state /\
     ?r. lower_history_restored h a r)) ==>
  w2n q.bp_state.vs_fmp < 2 ** 254
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `lower_history_pairs h pair`
    (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [lower_history_pairs_def]) >>
  `!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==> pair a < LENGTH h` by
    (rpt strip_tac >>
     drule_all lower_budget_alloc_event >> strip_tac >>
     rename1 `EL a h = BudgetStep a p i fuel (OK post) next` >>
     mp_tac (Q.INST [`p` |-> `p`, `i` |-> `i`, `fuel` |-> `fuel`,
                     `post` |-> `post`, `next` |-> `next`]
       inl_decoder_cut_allocation_finished) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
     disch_then (qx_choose_then `b` (MAP_EVERY assume_tac o CONJUNCTS)) >>
     qpat_assum `!a. _ ==> _ \/ lower_history_restored _ _ _ \/ _`
       (qspec_then `a` mp_tac) >>
     impl_tac >- simp[] >>
     disch_then (DISJ_CASES_THEN2
       (MAP_EVERY assume_tac o CONJUNCTS)
       (DISJ_CASES_THEN2 assume_tac (MAP_EVERY assume_tac o CONJUNCTS)))
     >- first_assum ACCEPT_TAC
     >- (qpat_assum `lower_history_restored h a (pair a)`
           (mp_tac o REWRITE_RULE [lower_history_restored_def]) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `!j. _ ==> ~lower_event_allocates _ /\ _`
       (qspec_then `b` mp_tac) >> simp[] >> metis_tac[]) >>
  `!a. a < LENGTH h /\ lower_event_allocates (EL a h) /\
      lower_event_consumes (EL (pair a) h) ==>
    ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post` by
    (rpt strip_tac >>
     qpat_assum `!a. _ ==> ?fn ai pre op sz post ap af aq ep ei ef et eq ws. _`
       (qspec_then `a` mp_tac) >>
     impl_tac
     >- (qpat_assum `!a. _ ==> pair a < LENGTH h` (qspec_then `a` mp_tac) >> simp[]) >>
     disch_then (qx_choosel_then
       [`fn`, `ai`, `pre`, `op`, `sz`, `post`, `ap`, `af`, `aq`, `ep`, `ei`, `ef`, `et`, `eq`, `ws`]
       (assume_tac o CONJUNCT1)) >>
     qexistsl_tac [`fn`, `ai`, `pre`, `op`, `sz`, `post`] >> first_assum ACCEPT_TAC) >>
  mp_tac inl_completed_history_room >> asm_rewrite_tac[]
QED
