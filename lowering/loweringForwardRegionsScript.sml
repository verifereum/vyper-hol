Theory loweringForwardRegions
Ancestors
  loweringFirstRepeatCompose loweringFirstRepeatFragments
  asmSplice venomInst venomWf list rich_list pred_set arithmetic

Theorem lowering_loop_regions_forward_edges:
  ALL_DISTINCT (fn_labels fn) /\
  (!pre bb post. fn.fn_blocks = pre ++ bb::post ==>
    DISJOINT (set (bb_succs bb)) (set (MAP (\b. b.bb_label) (pre ++ [bb])))) ==>
  lowering_loop_regions exposed fn
Proof
  strip_tac >> simp[lowering_loop_regions_def] >> rpt gen_tac >> strip_tac >>
  fs[fn_cfg_edge_def] >>
  rename1 `MEM bb fn.fn_blocks` >>
  qpat_x_assum `bb.bb_label = p` (SUBST_ALL_TAC o SYM) >>
  qpat_assum `MEM bb fn.fn_blocks` (strip_assume_tac o ONCE_REWRITE_RULE [MEM_SPLIT]) >>
  rename1 `fn.fn_blocks = pre ++ bb::post` >>
  `~MEM bb.bb_label (MAP (\b. b.bb_label) pre)` by
    fs[fn_labels_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  `~MEM q (MAP (\b. b.bb_label) pre) /\ q <> bb.bb_label` by
    (first_x_assum (qspecl_then [`pre`, `bb`, `post`] mp_tac) >>
     simp[MAP_APPEND, DISJOINT_ALT'] >> metis_tac[]) >>
  `INDEX_OF bb.bb_label (fn_labels fn) = SOME (LENGTH pre)` by
    (simp[fn_labels_def, MAP_APPEND, INDEX_OF_APPEND] >>
     simp[INDEX_OF_def, INDEX_FIND_def]) >>
  `fn_labels fn = (MAP (\b. b.bb_label) pre ++ [bb.bb_label]) ++
     MAP (\b. b.bb_label) post` by simp[fn_labels_def, MAP_APPEND, APPEND_ASSOC] >>
  `INDEX_OF q (fn_labels fn) = OPTION_MAP ($+ (LENGTH pre + 1))
     (INDEX_OF q (MAP (\b. b.bb_label) post))` by
    (qpat_assum `fn_labels fn = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[Once INDEX_OF_APPEND]) >>
  qpat_x_assum `lowering_block_index fn q <= _` mp_tac >>
  PURE_REWRITE_TAC [lowering_block_index_def] >>
  qpat_assum `INDEX_OF bb.bb_label (fn_labels fn) = _` (PURE_ONCE_REWRITE_TAC o single) >>
  qpat_assum `INDEX_OF q (fn_labels fn) = _` (PURE_ONCE_REWRITE_TAC o single) >>
  Cases_on `INDEX_OF q (MAP (\b. b.bb_label) post)` >> simp[]
QED

Theorem lowering_loop_regions_append_forward:
  whole.fn_blocks = left.fn_blocks ++ right.fn_blocks /\
  DISJOINT (set (fn_labels left)) (set (fn_labels right)) /\
  exposed SUBSET protected /\
  lowering_loop_regions exposed left /\ lowering_loop_regions protected right /\
  (!p q. fn_cfg_edge right p q ==> ~MEM q (fn_labels left)) /\
  (!p q. fn_cfg_edge left p q /\ MEM q (fn_labels right) ==> q IN protected) ==>
  lowering_loop_regions exposed whole
Proof
  strip_tac >> irule lowering_loop_regions_append >>
  qexistsl_tac [`exposed`,`protected`,`left`,`right`] >> metis_tac[SUBSET_REFL]
QED

Theorem lowering_loop_regions_forward_head:
  whole.fn_blocks = head :: rest.fn_blocks /\
  ~MEM head.bb_label (fn_labels rest) /\
  ~MEM head.bb_label (bb_succs head) /\
  (!bb. MEM bb rest.fn_blocks ==> ~MEM head.bb_label (bb_succs bb)) /\
  (!q. MEM q (bb_succs head) /\ MEM q (fn_labels rest) ==> q IN protected) /\
  exposed SUBSET protected /\ lowering_loop_regions protected rest ==>
  lowering_loop_regions exposed whole
Proof
  strip_tac >>
  `lowering_loop_regions exposed (whole with fn_blocks := [head])` by
    (irule lowering_loop_regions_singleton >> qexists_tac `head` >> simp[]) >>
  irule lowering_loop_regions_append_forward >>
  qexistsl_tac [`whole with fn_blocks := [head]`,`protected`,`rest`] >>
  fs[fn_labels_def, fn_cfg_edge_def] >> metis_tac[]
QED

Theorem lowering_loop_regions_forward_tail:
  whole.fn_blocks = prefix.fn_blocks ++ [last] /\
  ~MEM last.bb_label (fn_labels prefix) /\
  (!q. MEM q (bb_succs last) ==> q <> last.bb_label /\ ~MEM q (fn_labels prefix)) /\
  lowering_loop_regions exposed prefix ==>
  lowering_loop_regions exposed whole
Proof
  strip_tac >>
  `lowering_loop_regions UNIV (whole with fn_blocks := [last])` by
    (irule lowering_loop_regions_singleton >> qexists_tac `last` >> simp[] >> metis_tac[]) >>
  irule (Q.INST [`protected` |-> `UNIV : string -> bool`]
    lowering_loop_regions_append_forward) >>
  simp[] >> qexistsl_tac [`prefix`,`whole with fn_blocks := [last]`] >>
  fs[fn_labels_def, fn_cfg_edge_def] >> metis_tac[]
QED

Theorem lowering_loop_regions_forward_branches:
  closed.fn_blocks = head :: (left.fn_blocks ++ right.fn_blocks) /\
  ALL_DISTINCT (fn_labels closed) /\
  ~MEM head.bb_label (bb_succs head) /\
  (!bb. MEM bb left.fn_blocks \/ MEM bb right.fn_blocks ==>
    ~MEM head.bb_label (bb_succs bb)) /\
  (!p q. fn_cfg_edge right p q ==> ~MEM q (fn_labels left)) /\
  (!p q. fn_cfg_edge left p q /\ MEM q (fn_labels right) ==> q IN protected) /\
  (!q. MEM q (bb_succs head) ==> q IN protected) /\
  exposed SUBSET protected /\ lowering_loop_regions protected left /\
  lowering_loop_regions protected right ==>
  lowering_loop_regions exposed closed
Proof
  strip_tac >>
  `ALL_DISTINCT (head.bb_label :: fn_labels left ++ fn_labels right)` by
    (qpat_x_assum `ALL_DISTINCT (fn_labels closed)` mp_tac >>
     simp[fn_labels_def, MAP_APPEND]) >>
  qabbrev_tac `arms = closed with fn_blocks := left.fn_blocks ++ right.fn_blocks` >>
  `lowering_loop_regions protected arms` by
    (irule lowering_loop_regions_append_forward >>
     qexistsl_tac [`left`,`protected`,`right`] >>
     fs[Abbr `arms`, fn_labels_def, MAP_APPEND, ALL_DISTINCT_APPEND, DISJOINT_ALT', DISJOINT_ALT] >>
     metis_tac[]) >>
  irule lowering_loop_regions_forward_head >>
  qexistsl_tac [`head`,`protected`,`arms`] >>
  fs[Abbr `arms`, fn_labels_def, MAP_APPEND, MEM_APPEND] >> metis_tac[]
QED
