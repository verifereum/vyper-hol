Theory loadElimTableRootFresh
Ancestors
  loadElimDefs loadElimStaticGeneration loadElimBoundaryProvenance
  loadElimTransferProvenance loadElimFrameVisits
  loadElimDefinitionCuts loadElimBackwardSelectionAudit
  loadElimRootDominance loadElimNormalizeAvailability
  loadElimConfiguredGeneration loadElimKeyReadOperational
  basePtrDefs memLocDefs
  dfAnalyzeDefs worklistDefs o1PassLift allocaHistory dftGasFromListTraceDefs
  cfgDefs cfgAnalysisProps venomWf venomWfProps venomInst venomExecProofs
  venomInstructionPositionProps venomExecSemantics venomState
  finite_map list rich_list arithmetic
  o2RootOccurrence o2HistoryTraceBridge loadElimOccurrence
  o2DynRootsDefs loadElimTraceOccurrences

Theorem le_configured_generation_nonphi:
  le_configured_context ctx /\ le_transfer_generates ctx inst key op ==>
  inst.inst_opcode <> PHI
Proof
  strip_tac >> strip_tac >>
  `load_transfer ctx inst (SOME FEMPTY) = SOME FEMPTY` by
    (drule_all le_configured_phi_transfer >> simp[unwrap_load_lattice_def]) >>
  drule le_transfer_generates_lookup >>
  disch_then (qspec_then `SOME FEMPTY` mp_tac) >>
  simp[unwrap_load_lattice_def]
QED

Overload "visit_offset"[local] = ``
  \r (rows : (basic_block # list_visit list) list).
    LENGTH (FLAT (MAP SND (TAKE r rows)))
``

Theorem le_visit_row_index[local]:
  !rows k. k < LENGTH (FLAT (MAP SND rows)) ==>
  ?r j. r < LENGTH rows /\ j < LENGTH (SND (EL r rows)) /\
        k = visit_offset r rows + j
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `k < LENGTH (SND h)`
  >- (qexistsl_tac [`0`, `k`] >> simp[]) >>
  `k - LENGTH (SND h) < LENGTH (FLAT (MAP SND rows))` by decide_tac >>
  first_x_assum drule >> strip_tac >>
  qexistsl_tac [`SUC r`, `j`] >> simp[] >> decide_tac
QED

Theorem le_visit_row_lookup[local]:
  !rows r j. r < LENGTH rows /\ j < LENGTH (SND (EL r rows)) ==>
  visit_offset r rows + j < LENGTH (FLAT (MAP SND rows)) /\
  EL (visit_offset r rows + j) (FLAT (MAP SND rows)) = EL j (SND (EL r rows))
Proof
  Induct >> simp[] >> qx_gen_tac `row` >> Cases
  >- (simp[] >> strip_tac >> simp[EL_APPEND1] >> decide_tac) >>
  simp[] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  `LENGTH (SND row) <= LENGTH (SND row) + visit_offset n rows + j` by decide_tac >>
  fs[EL_APPEND2] >> metis_tac[ADD_COMM]
QED

Theorem le_visit_row_order[local]:
  !rows r q j. r < q /\ q < LENGTH rows /\ j < LENGTH (SND (EL r rows)) ==>
  visit_offset r rows + j < visit_offset q rows
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `q` >> simp[] >>
  Cases_on `r` >> simp[] >> rpt strip_tac >>
  res_tac >> decide_tac
QED

Overload "root_dominates_generators"[local] = ``
  \fn ctx key aid.
    !gb gi op. MEM gb fn.fn_blocks /\ MEM gi gb.bb_instructions /\
     le_transfer_generates ctx gi key op ==>
     ?ab a. MEM ab fn.fn_blocks /\ MEM a ab.bb_instructions /\ a.inst_id = aid /\
       fn_dominates fn ab.bb_label gb.bb_label /\
       (ab = gb ==>
        ?m n. m < n /\ n < LENGTH gb.bb_instructions /\
              EL m gb.bb_instructions = a /\ EL n gb.bb_instructions = gi)
``

Theorem le_dominated_generator_position[local]:
  wf_function fn /\ MEM ab fn.fn_blocks /\
  a < LENGTH ab.bb_instructions /\ (EL a ab.bb_instructions).inst_id = aid /\
  MEM gb fn.fn_blocks /\ n < LENGTH gb.bb_instructions /\
  le_transfer_generates ctx (EL n gb.bb_instructions) key op /\
  root_dominates_generators fn ctx key aid ==>
  fn_dominates fn ab.bb_label gb.bb_label /\ (ab = gb ==> a < n)
Proof
  strip_tac >>
  last_x_assum (qspecl_then [`gb`, `EL n gb.bb_instructions`, `op`] mp_tac) >>
  simp[EL_MEM] >> strip_tac >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  rename1 `MEM root rb.bb_instructions` >>
  `?r. r < LENGTH rb.bb_instructions /\ EL r rb.bb_instructions = root` by
    metis_tac[MEM_EL] >>
  `rb = ab /\ r = a` by metis_tac[fn_inst_ids_distinct_position_unique] >>
  gvs[] >> strip_tac >> gvs[] >>
  `m < LENGTH ab.bb_instructions` by decide_tac >>
  metis_tac[fn_inst_ids_distinct_position_unique]
QED

Theorem le_path_dominated_generation[local]:
  wf_function fn /\ fn_inst_wf fn /\ le_configured_context ctx /\
  EVERY (\bb. MEM bb fn.fn_blocks) blocks /\
  labels = MAP (\bb. bb.bb_label) blocks /\
  is_fn_path fn labels /\ fn_entry_label fn = SOME (HD labels) /\
  r <= q /\ q < LENGTH blocks /\ ab = EL r blocks /\ bb = EL q blocks /\
  a < LENGTH ab.bb_instructions /\ (EL a ab.bb_instructions).inst_id = aid /\
  cut < LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) bb.bb_label cut)) key = SOME vals /\
  root_dominates_generators fn ctx key aid ==>
  ?g n op. r <= g /\ g <= q /\ n < LENGTH (EL g blocks).bb_instructions /\
           (g = r ==> a < n) /\ (g = q ==> n < cut) /\
           le_transfer_generates ctx (EL n (EL g blocks).bb_instructions) key op
Proof
  strip_tac >>
  `q < LENGTH labels /\ r < LENGTH labels /\ r < LENGTH blocks` by
    (fs[] >> decide_tac) >>
  `EL r labels = ab.bb_label /\ EL q labels = bb.bb_label` by fs[EL_MAP] >>
  `MEM ab fn.fn_blocks /\ MEM bb fn.fn_blocks` by fs[EVERY_EL] >>
  drule_all le_splice_arrival >> strip_tac >>
  qabbrev_tac `path = pre ++ DROP r (TAKE (SUC q) labels)` >>
  `LENGTH path = LENGTH pre + SUC q - r` by
    (simp[Abbr`path`, LENGTH_TAKE] >> decide_tac) >>
  `path <> []` by
    (strip_tac >> qpat_x_assum `LENGTH path = _` mp_tac >>
     simp[] >> decide_tac) >>
  `cut <= LENGTH bb.bb_instructions` by decide_tac >>
  drule le_analyze_accumulating_fixpoint >> strip_tac >>
  drule_at (Pat `FLOOKUP _ _ = SOME _`) le_static_path_presence_generation >>
  disch_then (qspec_then `path` mp_tac) >>
  impl_tac >- simp[] >> strip_tac
  >- suspend "earlier" >>
  `?n. n < cut /\ n < LENGTH bb.bb_instructions /\
       EL n bb.bb_instructions = inst` by
    (qpat_x_assum `MEM inst (TAKE _ _)` mp_tac >>
     simp[MEM_EL, LENGTH_TAKE] >>
     disch_then (qx_choose_then `n` strip_assume_tac) >>
     `n < LENGTH bb.bb_instructions` by decide_tac >>
     qexists_tac `n` >> gvs[EL_TAKE]) >>
  `le_transfer_generates ctx (EL n bb.bb_instructions) key op` by simp[] >>
  `ab = bb ==> a < n` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `ab` |-> `ab`, `a` |-> `a`, `aid` |-> `aid`,
                     `gb` |-> `bb`, `n` |-> `n`, `ctx` |-> `ctx`, `key` |-> `key`,
                     `op` |-> `op`] le_dominated_generator_position) >>
     impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (ACCEPT_TAC o cj 2)) >>
  qexistsl_tac [`q`, `n`, `op`] >>
  qpat_assum `bb = EL q blocks` (fn th => REWRITE_TAC [GSYM th]) >> simp[]
QED

Resume le_path_dominated_generation[earlier]:
  `?n. n < LENGTH gb.bb_instructions /\ EL n gb.bb_instructions = inst` by
    metis_tac[MEM_EL] >>
  `le_transfer_generates ctx (EL n gb.bb_instructions) key op` by simp[] >>
  `fn_dominates fn ab.bb_label gb.bb_label /\ (ab = gb ==> a < n)` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `ab` |-> `ab`, `a` |-> `a`, `aid` |-> `aid`,
                     `gb` |-> `gb`, `n` |-> `n`, `ctx` |-> `ctx`, `key` |-> `key`,
                     `op` |-> `op`] le_dominated_generator_position) >>
     impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> simp[]) >>
  `LENGTH pre <= j` by
    (CCONTR_TAC >>
     `j < LENGTH pre` by decide_tac >>
     `MEM gb.bb_label pre` by
       (qpat_x_assum `gb.bb_label = EL j path` SUBST1_TAC >>
        simp[Abbr`path`, EL_APPEND1, EL_MEM]) >>
     mp_tac (Q.INST [`fn` |-> `fn`, `pre` |-> `pre`, `db` |-> `ab`,
                      `gb` |-> `gb`] le_first_arrival_no_earlier_dominance) >>
     impl_tac >-
       (qpat_assum `EL r labels = ab.bb_label` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
        rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     simp[]) >>
  qabbrev_tac `g = r + (j - LENGTH pre)` >>
  `r <= g /\ g < q /\ g < LENGTH blocks /\ g < LENGTH labels` by
    (fs[Abbr`g`] >> decide_tac) >>
  `gb.bb_label = EL g labels` by
    (qpat_x_assum `gb.bb_label = EL j path` SUBST1_TAC >>
     `j - LENGTH pre + r = g` by simp[Abbr`g`, ADD_COMM] >>
     simp[Abbr`path`, EL_APPEND2, EL_DROP, EL_TAKE, LENGTH_TAKE]) >>
  `gb = EL g blocks` by
    (irule same_label_same_block >> conj_tac
     >- (qpat_assum `gb.bb_label = EL g labels` (fn th => ONCE_REWRITE_TAC [th]) >>
         qpat_assum `labels = _` (fn th => ONCE_REWRITE_TAC [th]) >>
         simp[EL_MAP]) >>
     qexists_tac `fn` >> fs[EVERY_EL]) >>
  `g = r ==> ab = gb` by metis_tac[] >>
  qexistsl_tac [`g`, `n`, `op`] >>
  `g <= q /\ g <> q` by decide_tac >>
  metis_tac[]
QED

Finalise le_path_dominated_generation[local]

Theorem le_frame_block_lookup[local]:
  le_frame_block p fn row /\ j < LENGTH (SND row) ==>
  MEM (FST row) fn.fn_blocks /\
  phi_prefix_length (FST row).bb_instructions + j < LENGTH (FST row).bb_instructions /\
  ?e t. EL j (SND row) =
    (e,fn,EL (phi_prefix_length (FST row).bb_instructions + j)
             (FST row).bb_instructions,t) /\
    t.vs_current_bb = (FST row).bb_label /\
    t.vs_inst_idx = phi_prefix_length (FST row).bb_instructions + j
Proof
  Cases_on `row` >> simp[le_frame_block_def] >> strip_tac >>
  first_x_assum drule >> metis_tac[]
QED

Theorem le_table_root_fresh_dominated:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  vs = frame_visits [] (trace_function fuel X fn s) /\
  k < LENGTH vs /\ EL k vs = (e,fn,inst,t) /\
  key IN FDOM (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) t.vs_current_bb t.vs_inst_idx)) /\
  (!gb gi op. MEM gb fn.fn_blocks /\ MEM gi gb.bb_instructions /\
     le_transfer_generates ctx gi key op ==>
     ?ab a. MEM ab fn.fn_blocks /\ MEM a ab.bb_instructions /\ a.inst_id = aid /\
       fn_dominates fn ab.bb_label gb.bb_label /\
       (ab = gb ==>
        ?m n. m < n /\ n < LENGTH gb.bb_instructions /\
              EL m gb.bb_instructions = a /\ EL n gb.bb_instructions = gi)) ==>
  !i. i < k /\ (FST (SND (SND (EL i vs)))).inst_id = aid ==>
    ?j op. i < j /\ j < k /\
      le_transfer_generates ctx (FST (SND (SND (EL j vs)))) key op
Proof
  strip_tac >> gen_tac >> strip_tac >>
  `fn_entry_label fn = SOME s.vs_current_bb` by fs[fn_entry_state_def] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `lbl` |-> `s.vs_current_bb`,
                   `fuel` |-> `fuel`, `ctx` |-> `X`, `s` |-> `s`]
    le_frame_visits_path) >> simp[] >> strip_tac >>
  `i < LENGTH (FLAT (MAP SND rows)) /\ k < LENGTH (FLAT (MAP SND rows))` by
    metis_tac[LESS_TRANS] >>
  qspecl_then [`rows`, `i`] mp_tac le_visit_row_index >> simp[] >>
  disch_then (qx_choose_then `r` (qx_choose_then `x` strip_assume_tac)) >>
  qspecl_then [`rows`, `k`] mp_tac le_visit_row_index >> simp[] >>
  disch_then (qx_choose_then `q` (qx_choose_then `y` strip_assume_tac)) >>
  `r <= q` by
    (CCONTR_TAC >> `q < r` by decide_tac >>
     qspecl_then [`rows`, `q`, `r`, `y`] mp_tac le_visit_row_order >>
     simp[] >> decide_tac) >>
  `EL i vs = EL x (SND (EL r rows))` by
    (qspecl_then [`rows`, `r`, `x`] mp_tac le_visit_row_lookup >> simp[]) >>
  `EL k vs = EL y (SND (EL q rows))` by
    (qpat_x_assum `EL k vs = _` kall_tac >>
     qspecl_then [`rows`, `q`, `y`] mp_tac le_visit_row_lookup >> simp[]) >>
  `le_frame_block [] fn (EL r rows) /\ le_frame_block [] fn (EL q rows)` by
    fs[EVERY_EL] >>
  mp_tac (Q.INST [`row` |-> `EL r rows`, `p` |-> `[]:(num # num) list`,
                   `fn` |-> `fn`, `j` |-> `x`] le_frame_block_lookup) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`row` |-> `EL q rows`, `p` |-> `[]:(num # num) list`,
                   `fn` |-> `fn`, `j` |-> `y`] le_frame_block_lookup) >>
  simp[] >> strip_tac >>
  qabbrev_tac `blocks = MAP FST rows` >>
  qabbrev_tac `ab = FST (EL r rows)` >>
  qabbrev_tac `bb = FST (EL q rows)` >>
  qabbrev_tac `a = phi_prefix_length ab.bb_instructions + x` >>
  qabbrev_tac `cut = phi_prefix_length bb.bb_instructions + y` >>
  `t.vs_current_bb = bb.bb_label /\ t.vs_inst_idx = cut /\
   (EL a ab.bb_instructions).inst_id = aid` by gvs[] >>
  `?vals. FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) bb.bb_label cut)) key = SOME vals` by
    fs[FLOOKUP_DEF] >>
  `EVERY (\b. MEM b fn.fn_blocks) blocks` by
    (simp[Abbr`blocks`, EVERY_MAP, EVERY_MEM] >>
     qx_gen_tac `row` >> strip_tac >>
     `le_frame_block [] fn row` by fs[EVERY_MEM] >>
     Cases_on `row` >> fs[le_frame_block_def]) >>
  qabbrev_tac `labels = MAP (\b. b.bb_label) blocks` >>
  `labels = MAP (\row. (FST row).bb_label) rows` by
    simp[Abbr`labels`, Abbr`blocks`, MAP_MAP_o, combinTheory.o_DEF] >>
  `fn_entry_label fn = SOME (HD labels)` by
    (Cases_on `rows` >> gvs[]) >>
  `ab = EL r blocks /\ bb = EL q blocks /\ LENGTH blocks = LENGTH rows` by
    simp[Abbr`blocks`, Abbr`ab`, Abbr`bb`, EL_MAP] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `ctx` |-> `ctx`, `blocks` |-> `blocks`,
                   `labels` |-> `labels`, `r` |-> `r`, `q` |-> `q`,
                   `ab` |-> `ab`, `bb` |-> `bb`, `a` |-> `a`, `cut` |-> `cut`,
                   `key` |-> `key`, `aid` |-> `aid`, `vals` |-> `vals`]
    le_path_dominated_generation) >>
  impl_tac >-
    (qpat_assum `root_dominates_generators fn ctx key aid`
       (fn th => PURE_ONCE_REWRITE_TAC [EQT_INTRO th]) >>
     gvs[Abbr`a`, Abbr`cut`]) >>
  strip_tac >>
  `g < LENGTH rows` by decide_tac >>
  `EL g blocks = FST (EL g rows)` by simp[Abbr`blocks`, EL_MAP] >>
  qabbrev_tac `gb = FST (EL g rows)` >>
  `phi_prefix_length gb.bb_instructions <= n` by
    (CCONTR_TAC >>
     `n < phi_prefix_length gb.bb_instructions` by decide_tac >>
     metis_tac[history_phi_prefix_opcode, le_configured_generation_nonphi]) >>
  qabbrev_tac `z = n - phi_prefix_length gb.bb_instructions` >>
  `phi_prefix_length gb.bb_instructions + z = n` by
    (fs[Abbr`z`] >> decide_tac) >>
  `z < LENGTH (SND (EL g rows))` by
    (Cases_on `g = q` >- (gvs[Abbr`cut`, Abbr`bb`, Abbr`gb`] >> decide_tac) >>
     `SUC g < LENGTH rows` by decide_tac >>
     `LENGTH (SND (EL g rows)) + phi_prefix_length gb.bb_instructions =
         LENGTH gb.bb_instructions` by
       (qpat_assum `!j. SUC j < LENGTH rows ==> _` (qspec_then `g` mp_tac) >>
        simp[Abbr`gb`]) >>
     `n < LENGTH gb.bb_instructions` by fs[] >>
     decide_tac) >>
  qexistsl_tac [`visit_offset g rows + z`, `op`] >>
  conj_tac
  >- (Cases_on `g = r` >- (gvs[Abbr`a`, Abbr`ab`, Abbr`gb`] >> decide_tac) >>
     `r < g` by decide_tac >>
     qspecl_then [`rows`, `r`, `g`, `x`] mp_tac le_visit_row_order >>
     simp[] >> decide_tac) >>
  conj_tac
  >- (Cases_on `g = q` >- (gvs[Abbr`cut`, Abbr`bb`, Abbr`gb`] >> decide_tac) >>
     `g < q` by decide_tac >>
     qspecl_then [`rows`, `g`, `q`, `z`] mp_tac le_visit_row_order >>
     simp[] >> decide_tac) >>
  `le_frame_block [] fn (EL g rows)` by fs[EVERY_EL] >>
  qspecl_then [`rows`, `g`, `z`] mp_tac le_visit_row_lookup >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`row` |-> `EL g rows`, `p` |-> `[]:(num # num) list`,
                   `fn` |-> `fn`, `j` |-> `z`] le_frame_block_lookup) >>
  simp[] >> strip_tac >> fs[]
QED

Theorem le_rooted_generator_operand[local]:
  le_configured_context ctx /\ le_transfer_generates ctx inst (LK_Loc ml) op /\
  ml.ml_alloca = SOME (Allocation aid) ==>
  ?v off. MEM (Var v) inst.inst_operands /\
    bp_ptr_from_op ctx.lctx_bp (Var v) = SOME (Ptr (Allocation aid) off) /\
    ~bp_may_include_untracked_root ctx.lctx_dfg ctx.lctx_bp [] v
Proof
  simp[le_transfer_generates_def] >> strip_tac
  >- (drule_all le_configured_load_opcode >> strip_tac >>
      Cases_on `inst.inst_opcode = DLOAD`
      >- gvs[load_get_read_key_def, use_memloc_for_read_def] >>
      `MEM (inst.inst_opcode,ctx.lctx_addr_space)
         [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
          (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata)]` by fs[] >>
      drule_all (Q.SPEC `ctx.lctx_dfg` le_configured_read_location) >> strip_tac >>
      gvs[load_get_read_key_def, AllCaseEqs()] >>
      drule le_segment_root_operand >> simp[] >> metis_tac[]) >>
  drule_all le_configured_store_opcode >> strip_tac >>
  drule_all (Q.SPEC `ctx.lctx_dfg` le_configured_write_location) >> strip_tac >>
  gvs[load_get_write_key_def, AllCaseEqs()] >>
  drule le_segment_root_operand >> simp[] >> metis_tac[]
QED

Theorem le_root_dominates_generator[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  ml.ml_alloca = SOME (Allocation aid) /\
  allocation_is_dynamic ctx.lctx_dfg (Allocation aid) /\
  MEM gb fn.fn_blocks /\ MEM gi gb.bb_instructions /\
  le_transfer_generates ctx gi (LK_Loc ml) op ==>
  ?ab a. MEM ab fn.fn_blocks /\ MEM a ab.bb_instructions /\ a.inst_id = aid /\
    fn_dominates fn ab.bb_label gb.bb_label /\
    (ab = gb ==>
     ?m n. m < n /\ n < LENGTH gb.bb_instructions /\
           EL m gb.bb_instructions = a /\ EL n gb.bb_instructions = gi)
Proof
  strip_tac >> drule_all le_rooted_generator_operand >> strip_tac >>
  `def_available_at fn gb (SOME gi) v` by
    (`gi.inst_opcode <> PHI` by metis_tac[le_configured_generation_nonphi] >>
     fs[wf_ssa_def, def_dominates_uses_def] >> first_x_assum drule_all >> simp[]) >>
  drule_all le_root_dominates >> strip_tac >>
  gvs[def_available_at_def] >>
  `ssa_form fn` by fs[wf_ssa_def]
  >- (`def_inst = a` by metis_tac[ssa_form_output_unique] >>
      `ab = def_bb` by metis_tac[wf_function_instruction_block] >>
      qexistsl_tac [`ab`, `a`] >> gvs[]) >>
  `def_inst = di` by metis_tac[ssa_form_output_unique] >>
  `def_bb = db` by metis_tac[wf_function_instruction_block] >> gvs[] >>
  qexistsl_tac [`ab`, `a`] >> simp[] >>
  conj_tac >- metis_tac[le_fn_dominates_trans] >> strip_tac >> gvs[] >>
  `db = ab` by metis_tac[le_fn_dominates_antisym, same_label_same_block] >>
  gvs[] >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  `n < LENGTH ab.bb_instructions /\ i < LENGTH ab.bb_instructions` by decide_tac >>
  `n = i` by metis_tac[inst_ids_el_eq] >>
  qexistsl_tac [`m`, `j`] >> simp[] >> decide_tac
QED

Theorem le_table_root_fresh:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  vs = frame_visits [] (trace_function fuel X fn s) /\
  k < LENGTH vs /\ EL k vs = (e,fn,inst,t) /\
  key = LK_Loc ml /\ ml.ml_alloca = SOME (Allocation aid) /\
  allocation_is_dynamic ctx.lctx_dfg (Allocation aid) /\
  key IN FDOM (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) t.vs_current_bb t.vs_inst_idx)) ==>
  !i. i < k /\ (FST (SND (SND (EL i vs)))).inst_id = aid ==>
    ?j op. i < j /\ j < k /\
      le_transfer_generates ctx (FST (SND (SND (EL j vs)))) key op
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`, `s` |-> `s`, `ctx` |-> `ctx`, `vs` |-> `vs`,
                   `fuel` |-> `fuel`, `X` |-> `X`, `k` |-> `k`, `e` |-> `e`,
                   `inst` |-> `inst`, `t` |-> `t`, `key` |-> `key`, `aid` |-> `aid`]
    le_table_root_fresh_dominated) >>
  simp[] >> impl_tac
  >- (rpt strip_tac >> irule le_root_dominates_generator >> metis_tac[]) >>
  simp[]
QED

Theorem le_table_root_no_reallocation:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  vs = frame_visits [] (trace_function fuel X fn s) /\ vs = prefix ++ suffix /\
  LIST_REL (\(i,u) (e,f,j,v). f = fn /\ i = j /\ u = v)
    ((le_occ_visits pre ++ [(gen,u)]) ++ le_occ_visits mid ++ [(inst,t)]) prefix /\
  key = LK_Loc ml /\ ml.ml_alloca = SOME (Allocation aid) /\
  allocation_is_dynamic ctx.lctx_dfg (Allocation aid) /\
  key IN FDOM (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) t.vs_current_bb t.vs_inst_idx)) /\
  (!bb n k v w op. MEM (StepOcc bb n k v w) mid ==>
    ~le_transfer_generates ctx (EL n bb.bb_instructions) key op) ==>
  !j. LENGTH (le_occ_visits pre) < j /\
      j < SUC (LENGTH (le_occ_visits pre)) + LENGTH (le_occ_visits mid) ==>
      (FST (SND (SND (EL j vs)))).inst_id <> aid
Proof
  strip_tac >> gen_tac >> strip_tac >> strip_tac >>
  qabbrev_tac `prior_visits = le_occ_visits pre ++ [(gen,u)]` >>
  qabbrev_tac `k = LENGTH prior_visits + LENGTH (le_occ_visits mid)` >>
  `LENGTH prior_visits = SUC (LENGTH (le_occ_visits pre))` by simp[Abbr `prior_visits`] >>
  `k < LENGTH vs /\ ?e. EL k vs = (e,fn,inst,t)` by
    (qpat_assum `LIST_REL _ _ prefix`
       (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
         frame_history_trace_prefix_index)) >>
     impl_tac >- simp[Abbr `k`] >>
     simp[Abbr `k`, EL_APPEND_EQN]) >>
  `j < k` by simp[Abbr `k`] >>
  drule_all le_table_root_fresh >> strip_tac >>
  rename1 `j < next` >>
  `LENGTH prior_visits <= next /\ next - LENGTH prior_visits < LENGTH (le_occ_visits mid)` by
    (fs[Abbr `k`] >> decide_tac) >>
  qspecl_then [`mid`, `next - LENGTH prior_visits`] mp_tac le_occ_visits_at >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then
    [`cut`, `bb`, `n`, `stepfuel`, `win`, `wout`, `tail`] strip_assume_tac) >>
  `?e. EL next vs = (e,fn,EL n bb.bb_instructions,win)` by
    (qpat_assum `LIST_REL _ _ prefix`
       (mp_tac o Q.INST [`k` |-> `next`] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] frame_history_trace_prefix_index)) >>
     impl_tac >- (simp[] >> fs[Abbr `k`] >> decide_tac) >>
     simp[EL_APPEND_EQN] >> metis_tac[]) >>
  `MEM (StepOcc bb n stepfuel win wout) mid` by simp[] >>
  fs[] >> metis_tac[]
QED

Theorem le_table_root_sites_stable:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  vs = frame_visits [] (trace_function fuel X fn s) /\ vs = prefix ++ suffix /\
  LIST_REL (\(i,u) (e,f,j,v). f = fn /\ i = j /\ u = v)
    ((le_occ_visits pre ++ [(gen,u)]) ++ le_occ_visits mid ++ [(inst,t)]) prefix /\
  key = LK_Loc ml /\ ml.ml_alloca = SOME (Allocation aid) /\
  allocation_is_dynamic ctx.lctx_dfg (Allocation aid) /\
  key IN FDOM (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) t.vs_current_bb t.vs_inst_idx)) /\
  (!bb n k v w op. MEM (StepOcc bb n k v w) mid ==>
     ~le_transfer_generates ctx (EL n bb.bb_instructions) key op) ==>
  !j n. SUC (LENGTH (le_occ_visits pre)) <= j /\
        j <= SUC (LENGTH (le_occ_visits pre)) + LENGTH (le_occ_visits mid) ==>
    FLOOKUP (roots_at vs j).re_counts aid =
      FLOOKUP (roots_at vs (SUC (LENGTH (le_occ_visits pre)))).re_counts aid /\
    FLOOKUP (roots_at vs j).re_sites (aid,n) =
      FLOOKUP (roots_at vs (SUC (LENGTH (le_occ_visits pre)))).re_sites (aid,n)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`, `ctx` |-> `ctx`, `vs` |-> `vs`,
    `s` |-> `s`, `X` |-> `X`, `fuel` |-> `fuel`, `prefix` |-> `prefix`,
    `suffix` |-> `suffix`, `pre` |-> `pre`, `gen` |-> `gen`, `u` |-> `u`,
    `mid` |-> `mid`, `inst` |-> `inst`, `t` |-> `t`, `key` |-> `key`,
    `ml` |-> `ml`, `aid` |-> `aid`] le_table_root_no_reallocation) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qx_genl_tac [`j`, `n`] >> strip_tac >>
  `SUC (LENGTH (le_occ_visits pre)) + LENGTH (le_occ_visits mid) < LENGTH vs` by
    (qpat_assum `LIST_REL _ _ prefix`
       (mp_tac o Q.INST [`k` |-> `SUC (LENGTH (le_occ_visits pre)) + LENGTH (le_occ_visits mid)`,
         `suffix` |-> `suffix`] o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
         frame_history_trace_prefix_index)) >>
     simp[]) >>
  match_mp_tac (Q.INST [`vs` |-> `vs`, `aid` |-> `aid`,
    `k` |-> `SUC (LENGTH (le_occ_visits pre))`,
    `j` |-> `j`, `n` |-> `n`] le_roots_at_allocation_unchanged) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- decide_tac >>
  qx_gen_tac `step_index` >> strip_tac >>
  qpat_assum `!j. LENGTH (le_occ_visits pre) < j /\ _ ==> _`
    (qspec_then `step_index` match_mp_tac) >> decide_tac
QED

Theorem le_table_root_sites_stable_from_generator:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  vs = frame_visits [] (trace_function fuel X fn s) /\ vs = prefix ++ suffix /\
  LIST_REL (\(i,u) (e,f,j,v). f = fn /\ i = j /\ u = v)
    ((le_occ_visits pre ++ [(gen,u)]) ++ le_occ_visits mid ++ [(inst,t)]) prefix /\
  key = LK_Loc ml /\ ml.ml_alloca = SOME (Allocation aid) /\
  allocation_is_dynamic ctx.lctx_dfg (Allocation aid) /\
  key IN FDOM (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) t.vs_current_bb t.vs_inst_idx)) /\
  le_transfer_generates ctx gen key op /\
  (!bb n k v w value. MEM (StepOcc bb n k v w) mid ==>
     ~le_transfer_generates ctx (EL n bb.bb_instructions) key value) ==>
  !j n. LENGTH (le_occ_visits pre) <= j /\
        j <= SUC (LENGTH (le_occ_visits pre)) + LENGTH (le_occ_visits mid) ==>
    FLOOKUP (roots_at vs j).re_counts aid =
      FLOOKUP (roots_at vs (LENGTH (le_occ_visits pre))).re_counts aid /\
    FLOOKUP (roots_at vs j).re_sites (aid,n) =
      FLOOKUP (roots_at vs (LENGTH (le_occ_visits pre))).re_sites (aid,n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `ctx` |-> `ctx`, `vs` |-> `vs`,
    `s` |-> `s`, `X` |-> `X`, `fuel` |-> `fuel`, `prefix` |-> `prefix`,
    `suffix` |-> `suffix`, `pre` |-> `pre`, `gen` |-> `gen`, `u` |-> `u`,
    `mid` |-> `mid`, `inst` |-> `inst`, `t` |-> `t`, `key` |-> `key`,
    `ml` |-> `ml`, `aid` |-> `aid`] le_table_root_sites_stable) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qabbrev_tac `k = LENGTH (le_occ_visits pre)` >>
  `k < LENGTH vs /\ ?e. EL k vs = (e,fn,gen,u)` by
    (qpat_assum `LIST_REL _ _ prefix`
       (mp_tac o Q.INST [`k` |-> `k`, `suffix` |-> `suffix`] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] frame_history_trace_prefix_index)) >>
     simp[Abbr `k`, EL_APPEND_EQN]) >>
  pop_assum strip_assume_tac >>
  `dyn_alloc_site gen u = NONE` by
    (fs[le_transfer_generates_def] >>
     imp_res_tac le_configured_load_opcode >>
     imp_res_tac le_configured_store_opcode >> gvs[dyn_alloc_site_def]) >>
  `(roots_at vs (SUC k)).re_counts = (roots_at vs k).re_counts /\
   (roots_at vs (SUC k)).re_sites = (roots_at vs k).re_sites` by
    (`roots_at vs (SUC k) =
      visit_roots (gen_step gen u (roots_at vs k)) (EL (SUC k) vs)` by
       simp[roots_at_def, TAKE_SUC, FOLDL_APPEND, visit_step_def] >>
     pop_assum SUBST1_TAC >>
     qabbrev_tac `next = EL (SUC k) vs` >>
     PairCases_on `next` >>
     simp[visit_roots_def, entry_roots_def, gen_step_def] >>
     rpt CASE_TAC >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `j = k` >- simp[] >>
  `SUC k <= j` by decide_tac >>
  res_tac >> simp[]
QED
