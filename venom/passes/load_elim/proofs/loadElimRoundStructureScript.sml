Theory loadElimRoundStructure
Ancestors
  loadElimOriginHelpers
  loadElimDefs loadElimKeyShapeInvariant passSharedDefs passTransform
  analysisSimDefs passSimulationDefs passSimulationProps cfgDefs venomInst venomExecSemantics
  list rich_list indexedLists ctxLookupAgreeHelpers venomWf venomExecProps

Theorem le_configured_inst_successors:
  le_configured_context ctx ==>
  get_successors (load_elim_inst ctx actions ll inst) = get_successors inst
Proof
  strip_tac >>
  Cases_on `load_elim_inst ctx actions ll inst = inst` >- simp[] >>
  drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx`, `actions`] mp_tac) >>
  simp[] >> strip_tac >>
  gvs[le_configured_context_def, memory_config_def, storage_config_def,
      transient_config_def, dload_config_def, calldataload_config_def,
      get_successors_def, mk_assign_inst_def, mk_nop_inst_def, is_terminator_def]
QED

Theorem le_phi_list_successors:
  !ys. EVERY (\i. i.inst_opcode = PHI) ys ==>
    (case ys of [] => [] | _ => get_successors (LAST ys)) = []
Proof
  Induct >> simp[] >> rpt strip_tac >>
  Cases_on `ys` >> gvs[LAST_CONS_cond, get_successors_def, is_terminator_def]
QED

Theorem le_round_blocks:
  collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g result original fn = (actions,su',blocks) ==>
  LIST_REL (\bb b. b.bb_label = bb.bb_label /\
    ?tail. b.bb_instructions = phis_for_block actions bb.bb_label ++ tail /\
      LIST_REL (\i j. i = j \/ ?graph selected ll.
        j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i)
        bb.bb_instructions tail)
    fn.fn_blocks (FST (load_elim_one su ctx g result original fn)).fn_blocks
Proof
  strip_tac >> simp[load_elim_one_def, function_map_transform_def, LIST_REL_MAP2] >>
  drule le_collected_blocks_related >>
  disch_then (fn th => irule LIST_REL_mono >> irule_at Any th) >>
  rpt gen_tac >> BETA_TAC >>
  simp[load_elim_block_def, load_phi_prepend_def] >> metis_tac[]
QED

Theorem le_round_labels[simp]:
  fn_labels (FST (load_elim_one su ctx g result original fn)) = fn_labels fn
Proof
  Cases_on `collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g result original fn` >>
  PairCases_on `r` >> drule le_round_blocks >>
  simp[LIST_REL_EL_EQN, fn_labels_def, LIST_EQ_REWRITE, EL_MAP] >>
  metis_tac[]
QED

Theorem le_round_current_label_lookup:
  wf_function original /\ fn_labels fn = fn_labels original /\ MEM bb fn.fn_blocks ==>
  ?orig. lookup_block bb.bb_label original.fn_blocks = SOME orig
Proof
  strip_tac >>
  `MEM bb.bb_label (fn_labels fn)` by
    (simp[NoAsms, fn_labels_def, MEM_MAP] >> qexists_tac `bb` >> simp[]) >>
  `MEM bb.bb_label (fn_labels original)` by metis_tac[] >>
  fs[fn_labels_def, MEM_MAP] >>
  metis_tac[venomExecPropsTheory.MEM_lookup_block, wf_function_def, fn_labels_def]
QED

Triviality le_round_body_successors:
  LIST_REL (\i j. get_successors j = get_successors i) xs ys ==>
  (case ys of [] => [] | _ => get_successors (LAST ys)) =
  (case xs of [] => [] | _ => get_successors (LAST xs))
Proof
  Cases_on `xs` >> Cases_on `ys` >> simp[LIST_REL_EL_EQN, LAST_EL] >>
  strip_tac >> Cases_on `t'` >> gvs[] >>
  first_x_assum irule >> simp[]
QED

Theorem le_round_block_successors:
  le_configured_context ctx /\
  b.bb_instructions = prefix ++ tail /\
  EVERY (\i. i.inst_opcode = PHI) prefix /\
  LIST_REL (\i j. i = j \/ ?graph selected ll.
    j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i)
    bb.bb_instructions tail ==>
  bb_succs b = bb_succs bb
Proof
  strip_tac >>
  `LIST_REL (\i j. get_successors j = get_successors i) bb.bb_instructions tail` by
    (irule LIST_REL_mono >>
     qpat_x_assum `LIST_REL _ _ _` (irule_at Any) >>
     rpt gen_tac >> BETA_TAC >> strip_tac >> simp[] >>
     irule le_configured_inst_successors >>
     fs[le_configured_context_def]) >>
  drule le_round_body_successors >>
  Cases_on `tail`
  >- (fs[] >> drule le_phi_list_successors >>
      Cases_on `prefix` >> simp[bb_succs_def]) >>
  `LAST (prefix ++ h::t) = LAST (h::t)` by simp[LAST_APPEND_NOT_NIL] >>
  Cases_on `prefix ++ h::t` >> Cases_on `bb.bb_instructions` >>
  fs[bb_succs_def]
QED

Triviality le_cfg_of_related_blocks:
  LIST_REL (\bb b. b.bb_label = bb.bb_label /\ bb_succs b = bb_succs bb)
    fn.fn_blocks fn'.fn_blocks ==>
  cfg_analyze fn' = cfg_analyze fn
Proof
  strip_tac >>
  `MAP (\bb. bb.bb_label) fn'.fn_blocks = MAP (\bb. bb.bb_label) fn.fn_blocks /\
   MAP (\bb. (bb.bb_label,bb_succs bb)) fn'.fn_blocks =
   MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks` by
    fs[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >>
  `!bbs succs. build_preds bbs succs =
    FOLDL (\m lbl.
      FOLDR (\succ m2. m2 |+ (succ,
        ordered_set_insert lbl (fmap_lookup_list m2 succ)))
        m (fmap_lookup_list succs lbl))
      (FOLDL (\m lbl. m |+ (lbl,[])) FEMPTY (MAP (\bb. bb.bb_label) bbs))
      (MAP (\bb. bb.bb_label) bbs)` by
    simp[build_preds_def, init_preds_def, FOLDL_MAP, combinTheory.o_DEF] >>
  `!bbs. build_succs bbs =
    FOLDL (\m entry. m |+ entry)
      (FOLDL (\m lbl. m |+ (lbl,[])) FEMPTY (MAP (\bb. bb.bb_label) bbs))
      (MAP (\bb. (bb.bb_label,bb_succs bb)) bbs)` by
    simp[build_succs_def, init_succs_def, FOLDL_MAP, combinTheory.o_DEF] >>
  `!succs. build_preds fn'.fn_blocks succs = build_preds fn.fn_blocks succs` by simp[] >>
  `build_succs fn'.fn_blocks = build_succs fn.fn_blocks` by simp[] >>
  qpat_x_assum `!bbs succs. build_preds bbs succs = _` kall_tac >>
  qpat_x_assum `!bbs. build_succs bbs = _` kall_tac >>
  simp[cfg_analyze_def, entry_block_def] >>
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >> fs[]
QED

Theorem le_round_blocks_successors:
  le_configured_context ctx ==>
  LIST_REL (\bb b. b.bb_label = bb.bb_label /\ bb_succs b = bb_succs bb)
    fn.fn_blocks (FST (load_elim_one su ctx g result original fn)).fn_blocks
Proof
  strip_tac >>
  qabbrev_tac `collected = collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (fn th => irule LIST_REL_mono >>
              irule_at Any (MATCH_MP le_round_blocks (SYM th))) >>
  rpt gen_tac >> BETA_TAC >> strip_tac >> simp[] >>
  irule le_round_block_successors >>
  qexistsl_tac [`ctx`, `phis_for_block collected0 x.bb_label`, `tail`] >>
  simp[phis_for_block_def, EVERY_MAP, EVERY_FILTER]
QED

Theorem le_round_cfg:
  le_configured_context ctx ==>
  cfg_analyze (FST (load_elim_one su ctx g result original fn)) = cfg_analyze fn
Proof
  metis_tac[le_cfg_of_related_blocks, le_round_blocks_successors]
QED

Theorem le_round_entry:
  fn_entry_label (FST (load_elim_one su ctx g result original fn)) = fn_entry_label fn
Proof
  qabbrev_tac `collected = collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP le_round_blocks o SYM) >>
  simp[fn_entry_label_def, entry_block_def] >>
  Cases_on `fn.fn_blocks` >>
  Cases_on `(FST (load_elim_one su ctx g result original fn)).fn_blocks` >>
  simp[]
QED

Theorem le_round_unchanged_opcode_origin:
  MEM i (fn_insts (FST (load_elim_one su ctx g result original fn))) /\
  ~MEM i.inst_opcode [PHI; ASSIGN; NOP] ==>
  MEM i (fn_insts fn)
Proof
  qabbrev_tac `collected = collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP le_round_blocks o SYM) >>
  simp[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[]
  >- (drule phis_for_block_member >> strip_tac >> gvs[]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[]
  >- metis_tac[] >>
  rename1 `MEM (load_elim_inst (ctx with lctx_dfg := graph) selected ll src) tail` >>
  Cases_on `load_elim_inst (ctx with lctx_dfg := graph) selected ll src = src`
  >- metis_tac[] >>
  drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx with lctx_dfg := graph`, `selected`] mp_tac) >>
  simp[] >> strip_tac >> gvs[mk_assign_inst_def, mk_nop_inst_def]
QED

Theorem le_round_invoke_origin:
  MEM i (fn_insts (FST (load_elim_one su ctx g result original fn))) /\
  i.inst_opcode = INVOKE ==>
  MEM i (fn_insts fn)
Proof
  strip_tac >> irule le_round_unchanged_opcode_origin >> simp[] >> metis_tac[]
QED

Theorem le_supplied_invoke_origin:
  MEM i (fn_insts (FST (load_elim_function_supplied su fn))) /\
  i.inst_opcode = INVOKE ==>
  MEM i (fn_insts fn)
Proof
  PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, pairTheory.UNCURRY] >>
  BETA_TAC >> strip_tac >>
  ntac 5 (qpat_x_assum `MEM i (fn_insts (FST (load_elim_one _ _ _ _ _ _)))`
    (fn th => assume_tac (MATCH_MP le_round_invoke_origin
      (CONJ th (ASSUME ``i.inst_opcode = INVOKE``))))) >>
  first_assum ACCEPT_TAC
QED

Theorem load_elim_round_opcode_absence:
  excluded <> PHI /\ excluded <> ASSIGN /\ excluded <> NOP /\
  EVERY (\i. i.inst_opcode <> excluded) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> excluded)
    (fn_insts (FST (load_elim_one su ctx g result original fn)))
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM inst (fn_insts (FST (load_elim_one _ _ _ _ _ _)))` >>
  `MEM inst (fn_insts fn)` by (drule le_round_unchanged_opcode_origin >> simp[]) >>
  metis_tac[]
QED

Theorem load_elim_supplied_dload_count_le:
  LENGTH (FILTER (\i. i.inst_opcode = DLOAD)
    (fn_insts (FST (load_elim_function_supplied su fn)))) <=
  LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts fn))
Proof
  qabbrev_tac `tally = \xs. LENGTH (FILTER (\i. i.inst_opcode = DLOAD) xs)` >>
  `!xs ys. LIST_REL (\i j. j.inst_opcode = DLOAD ==> j = i) xs ys ==>
    tally ys <= tally xs` by
    (ho_match_mp_tac LIST_REL_ind >> simp[Abbr `tally`] >> rpt strip_tac >>
     rename1 `j.inst_opcode = DLOAD ==> j = i` >>
     Cases_on `j.inst_opcode = DLOAD` >> Cases_on `i.inst_opcode = DLOAD` >>
     gvs[] >> decide_tac) >>
  `!xs ys. LIST_REL (\bb b. tally b.bb_instructions <= tally bb.bb_instructions) xs ys ==>
    tally (fn_insts_blocks ys) <= tally (fn_insts_blocks xs)` by
    (ho_match_mp_tac LIST_REL_ind >> simp[Abbr `tally`, fn_insts_blocks_def,
                                        FILTER_APPEND_DISTRIB] >> rpt strip_tac >> decide_tac) >>
  `!su ctx g result original cur.
    tally (fn_insts (FST (load_elim_one su ctx g result original cur))) <=
    tally (fn_insts cur)` by
    (rpt gen_tac >> PURE_REWRITE_TAC [fn_insts_def] >> first_x_assum match_mp_tac >>
     Cases_on `collect_phi_actions su (MAX (fn_max_inst_id cur) (PRE su.irs_next_inst))
       ctx g result original cur` >> PairCases_on `r` >>
     drule le_round_blocks >> strip_tac >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >> rpt gen_tac >> BETA_TAC >> strip_tac >>
     rename1 `b.bb_instructions = phis_for_block actions bb.bb_label ++ tail` >>
     `FILTER (\i. i.inst_opcode = DLOAD) (phis_for_block actions bb.bb_label) = []` by
       simp[FILTER_EQ_NIL, phis_for_block_def, EVERY_MAP] >>
     `tally b.bb_instructions = tally tail` by simp[Abbr `tally`, FILTER_APPEND_DISTRIB] >>
     asm_simp_tac bool_ss [] >> first_x_assum match_mp_tac >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >> rpt gen_tac >> BETA_TAC >> strip_tac >> simp[] >>
     rename1 `load_elim_inst (ctx with lctx_dfg := graph) selected ll i = i` >>
     Cases_on `load_elim_inst (ctx with lctx_dfg := graph) selected ll i = i` >- simp[] >>
     drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
     disch_then (qspecl_then [`ll`, `ctx with lctx_dfg := graph`, `selected`] mp_tac) >>
     simp[] >> strip_tac >> gvs[mk_assign_inst_def, mk_nop_inst_def]) >>
  PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, pairTheory.UNCURRY] >>
  BETA_TAC >> qunabbrev_tac `tally` >>
  qpat_assum `!su ctx g result original cur. _ <= _` (fn th =>
    let val round = BETA_RULE th in
      ntac 4 (irule arithmeticTheory.LESS_EQ_TRANS >> irule_at Any round) >> irule round
    end)
QED

Theorem le_round_no_memtop:
  le_configured_context ctx /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> MEMTOP)
    (fn_insts (FST (load_elim_one su ctx g result original fn)))
Proof
  strip_tac >> irule load_elim_round_opcode_absence >> simp[]
QED

Theorem le_configured_terminator_unchanged:
  le_configured_context ctx /\ is_terminator i.inst_opcode ==>
  load_elim_inst ctx actions ll i = i
Proof
  strip_tac >> irule loadElimOriginHelpersTheory.load_elim_inst_unchanged >>
  gvs[le_configured_context_def, memory_config_def, storage_config_def,
      transient_config_def, dload_config_def, calldataload_config_def] >>
  Cases_on `i.inst_opcode` >> fs[is_terminator_def]
QED

Theorem le_transformed_nonterm:
  ~is_terminator i.inst_opcode ==>
  ~is_terminator (load_elim_inst ctx actions ll i).inst_opcode
Proof
  strip_tac >> Cases_on `load_elim_inst ctx actions ll i = i` >- simp[] >>
  drule_at (Pat `transformed <> inst`) loadElimOriginHelpersTheory.load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx`, `actions`] mp_tac) >>
  simp[] >> strip_tac >>
  gvs[passSharedDefsTheory.mk_assign_inst_def, passSharedDefsTheory.mk_nop_inst_def,
      is_terminator_def]
QED
