Theory loadElimStaticPointClosure
Ancestors
  loadElimStaticPhiClosure loadElimRoundStructure loadElimRoundUniqueness loadElimDefs
  loadElimKeyShapeInvariant loadElimOriginHelpers branchOptCheckProofs
  loadElimOperationalHistory loadElimTargetWrites loadElimPhiCapture loadElimOccurrenceCoverage
  passSimulationProps passTransform passSharedDefs indexedLists venomWf venomInst
  venomExecProofs list rich_list arithmetic pred_set
  loadElimCopyGraph loadElimRootDominance o2RootOccurrence concretizeAnalysisScan
  dfgDefs passSharedProps basePtrDefs venomFnInstsProofs venomExecProps

Theorem le_round_block_coordinates:
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  ?tb tail.
    lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
    tb.bb_instructions = phis_for_block (FST (collect_phi_actions su
      (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn)) lbl ++ tail /\
    LIST_REL (\i j. i = j \/ ?graph selected ll.
      j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i)
      bb.bb_instructions tail
Proof
  strip_tac >>
  qabbrev_tac `collected = collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (assume_tac o MATCH_MP le_round_blocks o SYM) >>
  `bb.bb_label = lbl` by metis_tac[lookup_block_label] >>
  imp_res_tac lookup_block_LIST_REL >> gvs[] >> metis_tac[]
QED

Overload "le_round_inst_rewrite" = ``
  \i j. i = j \/
    (MEM i.inst_opcode [MLOAD; SLOAD; TLOAD; CALLDATALOAD; DLOAD] /\
      ?op. j = mk_assign_inst i op) \/
    (MEM i.inst_opcode [MSTORE; SSTORE; TSTORE] /\ j = mk_nop_inst i)``

Overload "le_round_body_rewrites" = ``
  \fn out. !lbl bb tb n.
    lookup_block lbl fn.fn_blocks = SOME bb /\
    lookup_block lbl out.fn_blocks = SOME tb /\ n < LENGTH bb.bb_instructions ==>
    le_round_inst_rewrite (EL n bb.bb_instructions)
      (EL (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n) tb.bb_instructions)``

Theorem le_round_body_rewrites_refl:
  le_round_body_rewrites fn fn
Proof
  rpt strip_tac >> `bb = tb` by metis_tac[optionTheory.SOME_11] >> gvs[]
QED

Theorem le_round_body_rewrites_step:
  le_configured_context ctx ==>
  le_round_body_rewrites fn (FST (load_elim_one su ctx g result original fn))
Proof
  strip_tac >>
  `MEM ctx.lctx_config.lc_load [MLOAD; SLOAD; TLOAD; CALLDATALOAD; DLOAD] /\
    !st. ctx.lctx_config.lc_store = SOME st ==> MEM st [MSTORE; SSTORE; TSTORE]` by
    gvs[le_configured_context_def, memory_config_def, storage_config_def,
        transient_config_def, calldataload_config_def, dload_config_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb`
    (strip_assume_tac o MATCH_MP (Q.INST [`su` |-> `su`, `ctx` |-> `ctx`,
      `g` |-> `g`, `result` |-> `result`, `original` |-> `original`]
      le_round_block_coordinates)) >>
  fs[LIST_REL_EL_EQN] >>
  first_x_assum (qspec_then `n` mp_tac) >>
  simp[EL_APPEND_EQN] >> strip_tac >> gvs[EL_APPEND_EQN] >>
  qabbrev_tac `i = EL n bb.bb_instructions` >>
  qabbrev_tac `j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i` >>
  Cases_on `i = j` >> simp[] >>
  `load_elim_inst (ctx with lctx_dfg := graph) selected ll i = j` by
    fs[Abbr `i`, Abbr `j`] >>
  `j <> i` by metis_tac[] >>
  drule_all load_elim_inst_changed >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  metis_tac[]
QED

Triviality le_round_inst_rewrite_trans:
  le_round_inst_rewrite i j /\ le_round_inst_rewrite j k ==>
  le_round_inst_rewrite i k
Proof
  rpt strip_tac >> gvs[mk_assign_inst_def, mk_nop_inst_def] >> metis_tac[]
QED

Theorem le_round_body_rewrites_trans:
  le_round_body_rewrites original fn /\ le_round_body_rewrites fn out /\
  (!lbl ob tb. lookup_block lbl original.fn_blocks = SOME ob /\
    lookup_block lbl out.fn_blocks = SOME tb ==>
    ?bb. lookup_block lbl fn.fn_blocks = SOME bb /\
      LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
      LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions) ==>
  le_round_body_rewrites original out
Proof
  strip_tac >> qx_genl_tac [`lbl`, `ob`, `tb`, `n`] >> strip_tac >>
  qpat_x_assum `!lbl ob tb. _ ==> _` drule_all >> strip_tac >>
  qabbrev_tac `k = LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n` >>
  `k < LENGTH bb.bb_instructions /\
   LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + k =
      LENGTH tb.bb_instructions - LENGTH ob.bb_instructions + n` by
    (simp[Abbr `k`] >> decide_tac) >>
  `le_round_inst_rewrite (EL n ob.bb_instructions) (EL k bb.bb_instructions)` by
    (qunabbrev_tac `k` >> qpat_assum `le_round_body_rewrites original fn`
      (qspecl_then [`lbl`, `ob`, `bb`, `n`] mp_tac) >> simp[]) >>
  `le_round_inst_rewrite (EL k bb.bb_instructions)
     (EL (LENGTH tb.bb_instructions - LENGTH ob.bb_instructions + n) tb.bb_instructions)` by
    (qpat_assum `le_round_body_rewrites fn out`
      (qspecl_then [`lbl`, `bb`, `tb`, `k`] mp_tac) >> simp[]) >>
  irule le_round_inst_rewrite_trans >> qexists `EL k bb.bb_instructions` >>
  fs[] >> metis_tac[]
QED

Theorem le_round_body_rewrite_at:
  le_round_body_rewrites fn out /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lookup_block lbl out.fn_blocks = SOME tb /\
  LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions /\
  m + LENGTH bb.bb_instructions = n + LENGTH tb.bb_instructions /\
  get_instruction bb n = SOME i ==>
  ?j. get_instruction tb m = SOME j /\ le_round_inst_rewrite i j
Proof
  strip_tac >> fs[get_instruction_def, AllCaseEqs()] >>
  `m < LENGTH tb.bb_instructions /\
   m = LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n` by decide_tac >>
  qpat_assum `!lbl bb tb n. _ ==> _`
    (qspecl_then [`lbl`, `bb`, `tb`, `n`] mp_tac) >>
  simp[]
QED

Triviality le_round_tracked_producer_unchanged:
  ssa_form original /\ MEM i (fn_insts original) /\ inst_wf i /\
  MEM v i.inst_outputs /\ bp_get_ptrs (bp_analyze (cfg_analyze original) original) v <> [] /\
  le_round_inst_rewrite i j ==> j = i
Proof
  strip_tac >> simp[]
  >- (mp_tac (Q.SPEC `i` passSharedPropsTheory.inst_wf_read1_shape) >>
      impl_tac >- fs[] >> strip_tac >>
      `i.inst_outputs = [v]` by fs[] >>
      drule_all le_analyzed_read_output_untracked >> simp[]) >>
  gvs[inst_wf_def, LENGTH_NIL]
QED

Theorem le_round_body_rewrites_tracked_defs:
  wf_function original /\ fn_inst_wf original /\ ssa_form original /\
  wf_function fn /\ ssa_form fn /\ fn_labels fn = fn_labels original /\
  le_round_body_rewrites original fn /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\
    ob.bb_label = bb.bb_label ==> LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  bp_get_ptrs (bp_analyze (cfg_analyze original) original) v <> [] ==>
  dfg_get_def (dfg_build_function fn) v = dfg_get_def (dfg_build_function original) v
Proof
  strip_tac >> drule_all le_bp_analyze_scanned_output >> strip_tac >>
  `MEM i (fn_insts original)` by metis_tac[bp_scan_insts_member] >>
  `?ob. MEM ob original.fn_blocks /\ MEM i ob.bb_instructions` by
    (fs[fn_insts_def, simplifyCfgLabelPropsTheory.fn_insts_blocks_mem] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `lookup_block ob.bb_label original.fn_blocks = SOME ob /\
   ?bb. lookup_block ob.bb_label fn.fn_blocks = SOME bb` by
    metis_tac[wf_lookup_block, le_round_current_label_lookup] >>
  pop_assum strip_assume_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = ob.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `?n. n < LENGTH ob.bb_instructions /\ EL n ob.bb_instructions = i` by
    metis_tac[MEM_EL] >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `m = LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n` >>
  `m < LENGTH bb.bb_instructions` by
    (`LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions` by metis_tac[] >>
     simp[Abbr `m`] >> decide_tac) >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `EL m bb.bb_instructions = i` by
    (irule le_round_tracked_producer_unchanged >> simp[] >>
     qpat_assum `le_round_body_rewrites original fn`
       (qspecl_then [`ob.bb_label`, `ob`, `bb`, `n`] mp_tac) >>
     simp[Abbr `m`] >> metis_tac[]) >>
  `MEM i (fn_insts fn)` by metis_tac[EL_MEM, MEM_fn_insts] >>
  metis_tac[le_ssa_output_def]
QED

Theorem le_round_point_replacement:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  n < LENGTH bb.bb_instructions /\
  i = EL n bb.bb_instructions /\
  j = EL (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n) tb.bb_instructions /\
  i <> j ==>
  (i.inst_opcode = ctx.lctx_config.lc_load \/
   ctx.lctx_config.lc_store = SOME i.inst_opcode) /\
  (j.inst_opcode = ASSIGN \/ j.inst_opcode = NOP)
Proof
  strip_tac >>
  qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb`
    (strip_assume_tac o MATCH_MP (Q.INST [`su` |-> `su`, `ctx` |-> `ctx`,
      `g` |-> `g`, `result` |-> `result`, `original` |-> `original`]
      le_round_block_coordinates)) >>
  fs[LIST_REL_EL_EQN] >>
  first_x_assum (qspec_then `n` mp_tac) >>
  simp[EL_APPEND_EQN] >> strip_tac >> gvs[EL_APPEND_EQN] >>
  mp_tac (Q.INST [`ctx` |-> `ctx with lctx_dfg := graph`,
    `actions` |-> `selected`, `inst` |-> `EL n bb.bb_instructions`, `transformed` |->
    `load_elim_inst (ctx with lctx_dfg := graph) selected ll (EL n bb.bb_instructions)`]
    load_elim_inst_changed) >>
  impl_tac >- metis_tac[] >>
  simp[] >> strip_tac >> gvs[mk_assign_inst_def, mk_nop_inst_def]
QED

Theorem le_round_unchanged_fetch:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  get_instruction bb k = SOME i /\
  (!graph selected ll. load_elim_inst (ctx with lctx_dfg := graph) selected ll i = i) ==>
  get_instruction tb (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + k) = SOME i
Proof
  strip_tac >>
  qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb`
    (strip_assume_tac o MATCH_MP (Q.INST [`su` |-> `su`, `ctx` |-> `ctx`, `g` |-> `g`,
      `result` |-> `result`, `original` |-> `original`] le_round_block_coordinates)) >>
  gvs[LIST_REL_EL_EQN, get_instruction_def, AllCaseEqs()] >>
  qpat_x_assum `!n. n < LENGTH _ ==> _` (qspec_then `k` mp_tac) >>
  simp[EL_APPEND_EQN] >> metis_tac[]
QED

Triviality le_round_body_phi_prefix:
  !xs ys. le_configured_context ctx /\
  LIST_REL (\i j. i = j \/ ?graph selected ll.
    j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i) xs ys ==>
  le_phi_prefix ys = le_phi_prefix xs
Proof
  Induct >> simp[] >> rpt gen_tac >>
  simp[LIST_REL_CONS1, PULL_EXISTS] >> rpt strip_tac >> gvs[le_phi_prefix_def] >>
  `le_configured_context (ctx with lctx_dfg := graph)` by
    fs[le_configured_context_def] >>
  Cases_on `h.inst_opcode = PHI` >>
  simp[le_configured_phi_classification, le_configured_phi_unchanged]
QED

Theorem le_round_phi_prefix:
  le_configured_context ctx /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  actions = FST (collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g result original fn) ==>
  le_phi_prefix tb.bb_instructions = phis_for_block actions lbl ++ le_phi_prefix bb.bb_instructions
Proof
  strip_tac >>
  mp_tac (Q.INST [`su` |-> `su`, `result` |-> `result`, `original` |-> `original`,
    `g` |-> `g`, `ctx` |-> `ctx`] le_round_block_coordinates) >>
  simp[] >> strip_tac >>
  `EVERY (\j. j.inst_opcode = PHI) (phis_for_block actions lbl)` by
    simp[phis_for_block_def, EVERY_MAP, EVERY_FILTER] >>
  drule le_phi_prefix_append >> simp[] >>
  drule_all le_round_body_phi_prefix >> simp[]
QED

Theorem le_round_visited_block_relation:
  collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g result original fn = (actions,su',blocks) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl original.fn_blocks = SOME orig /\
  cut = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions /\
  LIST_REL (\b b'. ?tail.
    b'.bb_label = b.bb_label /\
    b'.bb_instructions = TAKE
      (case lookup_block b.bb_label original.fn_blocks of
        NONE => 0
      | SOME ob => LENGTH b.bb_instructions - LENGTH ob.bb_instructions)
      b.bb_instructions ++ tail /\
    LIST_REL (R b)
      (MAPi (\n i. (n,i))
        (DROP (case lookup_block b.bb_label original.fn_blocks of
          NONE => 0
        | SOME ob => LENGTH b.bb_instructions - LENGTH ob.bb_instructions)
          b.bb_instructions)) tail) fn.fn_blocks blocks ==>
  ?tb tail.
    lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
    tb.bb_instructions = phis_for_block actions lbl ++ TAKE cut bb.bb_instructions ++ tail /\
    LIST_REL (R bb) (MAPi (\n i. (n,i)) (DROP cut bb.bb_instructions)) tail
Proof
  strip_tac >>
  `bb.bb_label = lbl` by metis_tac[lookup_block_label] >>
  imp_res_tac lookup_block_LIST_REL >>
  qpat_x_assum `(!b b'. _ ==> _) ==> !l b. lookup_block l fn.fn_blocks = SOME b ==> _` mp_tac >>
  impl_tac >- (BETA_TAC >> rpt strip_tac >> simp[]) >>
  disch_then (qspecl_then [`lbl`, `bb`] mp_tac) >> simp[] >> strip_tac >>
  rename1 `lookup_block lbl blocks = SOME visit_bb` >>
  qexistsl [`load_elim_block actions visit_bb`, `tail`] >>
  simp[load_elim_one_def, function_map_transform_def, lookup_block_map,
       load_elim_block_def, load_phi_prepend_def]
QED

Theorem le_round_visited_block_coordinates:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl original.fn_blocks = SOME orig /\
  omitted = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions ==>
  ?tb tail.
    lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
    tb.bb_instructions = phis_for_block (FST (collect_phi_actions su
      (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn)) lbl ++
      TAKE omitted bb.bb_instructions ++ tail /\
    LIST_REL (\(n,i) j. ?graph selected.
      set selected SUBSET set (FST (collect_phi_actions su
        (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn)) /\
      j = load_elim_inst (ctx with lctx_dfg := graph) selected
            (df_at NONE result lbl n) i)
      (MAPi (\n i. (n,i)) (DROP omitted bb.bb_instructions)) tail
Proof
  strip_tac >>
  qabbrev_tac `collected = collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (fn th => assume_tac (SYM th) >> mp_tac (MATCH_MP le_collected_block_bodies (SYM th))) >>
  strip_tac >>
  `bb.bb_label = lbl` by metis_tac[lookup_block_label] >>
  mp_tac (Q.INST [`cut` |-> `LENGTH bb.bb_instructions - LENGTH orig.bb_instructions`,
    `actions` |-> `collected0`, `su'` |-> `collected1`, `blocks` |-> `collected2`,
    `R` |-> `\b (n,i) j. ?graph selected.
      set selected SUBSET set collected0 /\
      j = load_elim_inst (ctx with lctx_dfg := graph) selected
        (df_at NONE result b.bb_label n) i`]
    le_round_visited_block_relation) >>
  simp[]
QED

Triviality le_round_coordinate_outputs:
  le_configured_context ctx /\ inst_wf i /\
  (i = j \/ ?graph selected ll.
    j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i) ==>
  j.inst_outputs = i.inst_outputs
Proof
  strip_tac >> gvs[] >> irule le_configured_outputs_retained >>
  fs[le_configured_context_def]
QED

Theorem le_visited_suffix_index:
  LENGTH original <= LENGTH source /\
  cut = LENGTH source - LENGTH original /\
  target = prefix ++ TAKE cut source ++ tail /\
  LIST_REL R (MAPi (\n i. (n,i)) (DROP cut source)) tail /\
  n < LENGTH original ==>
  LENGTH target = LENGTH prefix + LENGTH source /\
  R (n, EL (cut + n) source) (EL (LENGTH target - LENGTH original + n) target)
Proof
  strip_tac >>
  `cut <= LENGTH source` by decide_tac >>
  `LENGTH tail = LENGTH original` by (fs[LIST_REL_EL_EQN] >> decide_tac) >>
  `LENGTH target = LENGTH prefix + LENGTH source` by (simp[LENGTH_TAKE] >> decide_tac) >>
  `LENGTH target - LENGTH original + n = LENGTH prefix + cut + n` by decide_tac >>
  `EL (LENGTH target - LENGTH original + n) target = EL n tail` by
    (simp[EL_APPEND_EQN, LENGTH_TAKE] >> decide_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >> simp[LIST_REL_EL_EQN, EL_MAPi, EL_DROP] >>
  strip_tac >> first_x_assum (qspec_then `n` mp_tac) >>
  simp[] >> metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem le_round_member_coordinates:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl original.fn_blocks = SOME orig /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  MEM j tb.bb_instructions /\
  actions = FST (collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g result original fn) ==>
  MEM j (phis_for_block actions lbl) \/
  (?n. n < LENGTH bb.bb_instructions /\
    j = EL (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n) tb.bb_instructions /\
    (j = EL n bb.bb_instructions \/
     ?k graph selected.
       n = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + k /\
       k < LENGTH orig.bb_instructions /\ set selected SUBSET set actions /\
       j = load_elim_inst (ctx with lctx_dfg := graph) selected
             (df_at NONE result lbl k) (EL n bb.bb_instructions)))
Proof
  strip_tac >>
  qabbrev_tac `cut = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions` >>
  mp_tac (Q.INST [`su` |-> `su`, `ctx` |-> `ctx`, `g` |-> `g`,
    `result` |-> `result`, `original` |-> `original`, `fn` |-> `fn`,
    `lbl` |-> `lbl`, `bb` |-> `bb`, `orig` |-> `orig`, `omitted` |-> `cut`]
    le_round_visited_block_coordinates) >>
  impl_tac >- simp[Abbr `cut`] >> strip_tac >>
  rename1 `target.bb_instructions = _ ++ _` >>
  `target = tb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `target = tb` SUBST_ALL_TAC >>
  qpat_x_assum `actions = FST _` (fn th => rule_assum_tac (PURE_REWRITE_RULE [GSYM th])) >>
  Cases_on `MEM j (phis_for_block actions lbl)`
  >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  disj2_tac >>
  qabbrev_tac `prefix = phis_for_block actions lbl` >>
  `cut <= LENGTH bb.bb_instructions` by simp[Abbr `cut`] >>
  `LENGTH (TAKE cut bb.bb_instructions) = cut` by (irule LENGTH_TAKE >> simp[]) >>
  `LENGTH tail = LENGTH bb.bb_instructions - cut` by fs[LIST_REL_EL_EQN] >>
  `LENGTH tb.bb_instructions - LENGTH bb.bb_instructions = LENGTH prefix` by
    (simp[] >> decide_tac) >>
  Cases_on `MEM j (TAKE cut bb.bb_instructions)`
  >- (qpat_x_assum `MEM j (TAKE cut bb.bb_instructions)` mp_tac >>
      PURE_REWRITE_TAC [MEM_EL] >> disch_then (qx_choose_then `n` strip_assume_tac) >>
      `n < cut` by metis_tac[] >>
      `n < LENGTH bb.bb_instructions` by decide_tac >>
      qexists `n` >> simp[EL_APPEND_EQN, EL_TAKE, LENGTH_TAKE]) >>
  `MEM j tail` by metis_tac[MEM_APPEND] >>
  qpat_x_assum `MEM j tail` mp_tac >> rewrite_tac[MEM_EL] >>
  disch_then (qx_choose_then `k` strip_assume_tac) >>
  qpat_x_assum `LIST_REL _ _ tail` mp_tac >> simp[LIST_REL_EL_EQN, EL_MAPi, EL_DROP] >>
  disch_then (qspec_then `k` mp_tac) >> simp[] >> strip_tac >>
  `cut + k < LENGTH bb.bb_instructions` by decide_tac >>
  qexists `cut + k` >> simp[EL_APPEND_EQN, EL_TAKE, LENGTH_TAKE] >>
  disj2_tac >> qexistsl [`graph`, `selected`] >> fs[Abbr `cut`] >> decide_tac
QED

Theorem le_round_point_available:
  wf_function fn /\ fn_inst_wf fn /\ le_configured_context ctx /\
  MEM bb fn.fn_blocks /\ n < LENGTH bb.bb_instructions /\
  def_available_at fn bb (SOME (EL n bb.bb_instructions)) v /\
  lookup_block bb.bb_label
    (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb ==>
  def_available_at (FST (load_elim_one su ctx g result original fn)) tb
    (SOME (EL (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n)
      tb.bb_instructions)) v
Proof
  strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  drule le_round_block_coordinates >>
  disch_then (qspecl_then [`su`, `result`, `original`, `g`, `ctx`] strip_assume_tac) >>
  fs[def_available_at_def] >>
  rename1 `MEM di db.bb_instructions` >>
  `inst_wf di` by
    (qpat_x_assum `fn_inst_wf fn` (mp_tac o REWRITE_RULE [fn_inst_wf_def]) >>
     disch_then irule >> qexists `db` >> simp[]) >>
  `lookup_block db.bb_label fn.fn_blocks = SOME db` by
    (irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  qpat_x_assum `lookup_block db.bb_label fn.fn_blocks = SOME db`
    (strip_assume_tac o MATCH_MP (Q.INST [`su` |-> `su`, `result` |-> `result`,
      `original` |-> `original`, `g` |-> `g`, `ctx` |-> `ctx`] le_round_block_coordinates)) >>
  rename1 `lookup_block db.bb_label _ = SOME dt` >>
  `MEM dt (FST (load_elim_one su ctx g result original fn)).fn_blocks /\
    dt.bb_label = db.bb_label /\ tb.bb_label = bb.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  qexists `dt` >>
  simp[le_round_dominates] >>
  Cases_on `db = bb` >> gvs[]
  >- (rename1 `i < j` >>
      `j = n` by
        (irule inst_ids_el_eq >> qexistsl [`bb`, `fn`] >> gvs[wf_function_def]) >>
      gvs[] >> rename1 `i < n` >>
      qpat_x_assum `LIST_REL _ bb.bb_instructions _` mp_tac >>
      simp[LIST_REL_EL_EQN] >> strip_tac >>
      qmatch_asmsub_abbrev_tac `tb.bb_instructions = prefix ++ tail` >>
      `LENGTH prefix + i < LENGTH tb.bb_instructions /\
       LENGTH prefix + n < LENGTH tb.bb_instructions` by simp[] >>
      qexists `EL i tail` >> simp[EL_MEM, EL_APPEND_EQN] >>
      conj_tac
      >- (`(EL i tail).inst_outputs = (EL i bb.bb_instructions).inst_outputs` by
            (irule le_round_coordinate_outputs >> simp[] >> qexists `ctx` >>
             simp[] >> first_x_assum irule >> decide_tac) >>
          simp[]) >>
      qexistsl [`LENGTH prefix + i`, `LENGTH prefix + n`] >>
      simp[EL_APPEND_EQN]) >>
  `dt <> tb` by metis_tac[same_label_same_block] >>
  `?i. i < LENGTH db.bb_instructions /\ EL i db.bb_instructions = di` by
    metis_tac[MEM_EL] >>
  qpat_x_assum `LIST_REL _ db.bb_instructions _` mp_tac >>
  simp[LIST_REL_EL_EQN] >> strip_tac >>
  rename1 `dt.bb_instructions = _ ++ dtail` >>
  `(EL i dtail).inst_outputs = di.inst_outputs` by
    (irule le_round_coordinate_outputs >> simp[] >> qexists `ctx` >> simp[] >> metis_tac[]) >>
  qexists `EL i dtail` >> simp[EL_MEM]
QED

Theorem le_round_block_length:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb ==>
  LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions
Proof
  strip_tac >>
  qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb`
    (strip_assume_tac o MATCH_MP le_round_block_coordinates) >>
  gvs[LIST_REL_EL_EQN]
QED

Triviality le_round_point_outputs:
  fn_inst_wf fn /\ le_configured_context ctx /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  n < LENGTH bb.bb_instructions ==>
  (EL (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n)
    tb.bb_instructions).inst_outputs = (EL n bb.bb_instructions).inst_outputs
Proof
  strip_tac >>
  qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb`
    (strip_assume_tac o MATCH_MP (Q.INST [`su` |-> `su`, `ctx` |-> `ctx`,
      `g` |-> `g`, `result` |-> `result`, `original` |-> `original`]
      le_round_block_coordinates)) >>
  gvs[LIST_REL_EL_EQN, EL_APPEND_EQN] >>
  irule le_round_coordinate_outputs >> simp[] >> conj_tac
  >- (fs[fn_inst_wf_def] >> metis_tac[lookup_block_MEM, EL_MEM]) >>
  qexists `ctx` >> simp[]
QED

Theorem le_round_original_point_outputs:
  fn_inst_wf fn /\ le_configured_context ctx /\
  lookup_block lbl original.fn_blocks = SOME orig /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  LENGTH orig.bb_instructions <= LENGTH bb.bb_instructions /\
  n < LENGTH orig.bb_instructions ==>
  (EL (LENGTH tb.bb_instructions - LENGTH orig.bb_instructions + n)
    tb.bb_instructions).inst_outputs =
  (EL (LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n)
    bb.bb_instructions).inst_outputs
Proof
  strip_tac >> drule_all le_round_block_length >> strip_tac >>
  `LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n <
    LENGTH bb.bb_instructions` by decide_tac >>
  `LENGTH tb.bb_instructions - LENGTH orig.bb_instructions + n =
    LENGTH tb.bb_instructions - LENGTH bb.bb_instructions +
      (LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n)` by decide_tac >>
  qpat_x_assum `LENGTH tb.bb_instructions - LENGTH orig.bb_instructions + n = _`
    SUBST1_TAC >>
  irule le_round_point_outputs >> metis_tac[]
QED

Theorem le_round_original_point_available:
  wf_function fn /\ fn_inst_wf fn /\ le_configured_context ctx /\
  lookup_block lbl original.fn_blocks = SOME orig /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  LENGTH orig.bb_instructions <= LENGTH bb.bb_instructions /\
  n < LENGTH orig.bb_instructions /\
  def_available_at fn bb (SOME (EL (LENGTH bb.bb_instructions -
    LENGTH orig.bb_instructions + n) bb.bb_instructions)) v ==>
  def_available_at (FST (load_elim_one su ctx g result original fn)) tb
    (SOME (EL (LENGTH tb.bb_instructions - LENGTH orig.bb_instructions + n)
      tb.bb_instructions)) v
Proof
  strip_tac >> drule_all le_round_block_length >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n <
    LENGTH bb.bb_instructions` by decide_tac >>
  `LENGTH tb.bb_instructions - LENGTH orig.bb_instructions + n =
    LENGTH tb.bb_instructions - LENGTH bb.bb_instructions +
      (LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n)` by decide_tac >>
  qpat_x_assum `LENGTH tb.bb_instructions - LENGTH orig.bb_instructions + n = _`
    SUBST1_TAC >>
  irule le_round_point_available >> simp[]
QED

Theorem le_round_preserves_original_points:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  le_configured_context ctx /\ fn_labels original = fn_labels fn /\
  out = FST (load_elim_one su ctx g result original fn) /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !n. n < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n)
        bb.bb_instructions).inst_outputs = (EL n ob.bb_instructions).inst_outputs /\
      !v. def_available_at original ob (SOME (EL n ob.bb_instructions)) v ==>
        def_available_at fn bb
          (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n)
            bb.bb_instructions)) v) ==>
  !ob tb. MEM ob original.fn_blocks /\ MEM tb out.fn_blocks /\ ob.bb_label = tb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH tb.bb_instructions /\
    !n. n < LENGTH ob.bb_instructions ==>
      (EL (LENGTH tb.bb_instructions - LENGTH ob.bb_instructions + n)
        tb.bb_instructions).inst_outputs = (EL n ob.bb_instructions).inst_outputs /\
      !v. def_available_at original ob (SOME (EL n ob.bb_instructions)) v ==>
        def_available_at out tb
          (SOME (EL (LENGTH tb.bb_instructions - LENGTH ob.bb_instructions + n)
            tb.bb_instructions)) v
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  qabbrev_tac `out = FST (load_elim_one su ctx g result original fn)` >>
  `wf_function out` by metis_tac[le_round_preserves_wf_function] >>
  `fn_labels out = fn_labels fn` by simp[Abbr `out`] >>
  `?bb. lookup_block tb.bb_label fn.fn_blocks = SOME bb` by
    (irule le_round_current_label_lookup >> simp[] >> qexists `out` >> simp[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = tb.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `lookup_block tb.bb_label original.fn_blocks = SOME ob /\
    lookup_block tb.bb_label out.fn_blocks = SOME tb` by
    metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def] >>
  first_x_assum (qspecl_then [`ob`, `bb`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by
    (simp[Abbr `out`] >> irule le_round_block_length >> metis_tac[]) >>
  conj_tac >- decide_tac >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `n` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  conj_tac >- (unabbrev_all_tac >> metis_tac[le_round_original_point_outputs]) >>
  rpt strip_tac >> unabbrev_all_tac >> irule le_round_original_point_available >>
  metis_tac[]
QED

Theorem le_round_generated_output_available:
  wf_function fn /\ le_configured_context ctx /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  fn_dominates fn join lbl /\ n < LENGTH bb.bb_instructions /\
  MEM phi (phis_for_block (FST (collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn)) join) /\
  MEM v phi.inst_outputs ==>
  def_available_at (FST (load_elim_one su ctx g result original fn)) tb
    (SOME (EL (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n)
      tb.bb_instructions)) v
Proof
  strip_tac >>
  `?jb. lookup_block join fn.fn_blocks = SOME jb` by
    (`MEM join (fn_labels fn)` by
       metis_tac[fn_dominates_dom_reachable, codegenReadyComputeTheory.fn_reachable_cfg_analyze,
         cfgCorrectnessProofTheory.cfg_analyze_reachable_in_labels] >>
     fs[fn_labels_def, MEM_MAP] >>
     metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def]) >>
  qpat_x_assum `lookup_block join fn.fn_blocks = SOME jb`
    (strip_assume_tac o MATCH_MP (Q.INST [`su` |-> `su`, `result` |-> `result`,
      `original` |-> `original`, `g` |-> `g`, `ctx` |-> `ctx`] le_round_block_coordinates)) >>
  rename1 `lookup_block join _ = SOME tj` >>
  qpat_x_assum `lookup_block lbl fn.fn_blocks = SOME bb`
    (strip_assume_tac o MATCH_MP (Q.INST [`su` |-> `su`, `result` |-> `result`,
      `original` |-> `original`, `g` |-> `g`, `ctx` |-> `ctx`] le_round_block_coordinates)) >>
  `MEM tj (FST (load_elim_one su ctx g result original fn)).fn_blocks /\
    tj.bb_label = join /\ tb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  simp[def_available_at_def] >>
  qexistsl [`tj`, `phi`] >> simp[le_round_dominates] >>
  strip_tac >> gvs[] >>
  qmatch_asmsub_abbrev_tac `tb.bb_instructions = prefix ++ suffix` >>
  `?i. i < LENGTH prefix /\ EL i prefix = phi` by metis_tac[MEM_EL] >>
  fs[LIST_REL_EL_EQN] >>
  qexistsl [`i`, `LENGTH prefix + n`] >> simp[EL_APPEND_EQN] >> decide_tac
QED

Theorem le_round_phi_offset:
  le_configured_context ctx /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb ==>
  LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions /\
  phi_prefix_length tb.bb_instructions = LENGTH tb.bb_instructions -
    LENGTH bb.bb_instructions + phi_prefix_length bb.bb_instructions
Proof
  strip_tac >>
  qabbrev_tac `actions = FST (collect_phi_actions su (MAX (fn_max_inst_id fn)
    (PRE su.irs_next_inst)) ctx g result original fn)` >>
  `le_phi_prefix tb.bb_instructions = phis_for_block actions lbl ++ le_phi_prefix bb.bb_instructions` by
    (irule le_round_phi_prefix >> simp[Abbr `actions`] >>
     qexistsl [`ctx`, `fn`, `g`, `original`, `result`, `su`] >> simp[]) >>
  qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb`
    (strip_assume_tac o MATCH_MP (Q.INST [`su` |-> `su`, `ctx` |-> `ctx`,
      `g` |-> `g`, `result` |-> `result`, `original` |-> `original`]
      le_round_block_coordinates)) >>
  `tb = tb'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `tb = tb'` SUBST_ALL_TAC >>
  `LENGTH tail = LENGTH bb.bb_instructions` by metis_tac[LIST_REL_LENGTH] >>
  qpat_x_assum `le_phi_prefix tb'.bb_instructions = _` (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
  simp[le_phi_prefix_take, LENGTH_TAKE_EQ, phi_prefix_length_le, Abbr `actions`] >>
  decide_tac
QED
