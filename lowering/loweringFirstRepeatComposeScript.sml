Theory loweringFirstRepeatCompose
Ancestors
  loweringFirstRepeatPackage firstRepeatCfg firstRepeatCarry cfgTransform venomInst venomWf
  asmSplice list rich_list pred_set arithmetic

Definition lowering_block_index_def:
  lowering_block_index fn lbl =
    case INDEX_OF lbl (fn_labels fn) of
      NONE => LENGTH (fn_labels fn)
    | SOME n => n
End

Definition lowering_loop_region_def:
  lowering_loop_region exposed fn src header <=>
    num_preds fn header <= 2 /\
    ?region.
      region SUBSET set (fn_labels fn) /\ DISJOINT region exposed /\
      src IN region /\ header IN region /\
      !a b. fn_cfg_edge fn a b /\ b IN region /\ b <> header ==> a IN region
End

Definition lowering_loop_regions_def:
  lowering_loop_regions exposed fn <=>
    !p q. fn_cfg_edge fn p q /\ lowering_block_index fn q <= lowering_block_index fn p ==>
      lowering_loop_region exposed fn p q
End

Triviality block_index_mem:
  lowering_block_index fn lbl <= LENGTH (fn_labels fn) /\
  (lowering_block_index fn lbl < LENGTH (fn_labels fn) <=> MEM lbl (fn_labels fn))
Proof
  rewrite_tac[lowering_block_index_def] >> Cases_on `INDEX_OF lbl (fn_labels fn)` >>
  simp[] >> fs[INDEX_OF_eq_NONE, INDEX_OF_eq_SOME] >> metis_tac[EL_MEM, LESS_IMP_LESS_OR_EQ]
QED

Triviality block_index_append:
  whole.fn_blocks = left.fn_blocks ++ right.fn_blocks ==>
  lowering_block_index whole lbl =
    if MEM lbl (fn_labels left) then lowering_block_index left lbl
    else LENGTH (fn_labels left) + lowering_block_index right lbl
Proof
  simp[lowering_block_index_def, fn_labels_def, MAP_APPEND, INDEX_OF_APPEND] >>
  strip_tac >> IF_CASES_TAC >> simp[]
  >- (Cases_on `INDEX_OF lbl (MAP (\bb. bb.bb_label) left.fn_blocks)` >>
      gvs[INDEX_OF_eq_NONE]) >>
  Cases_on `INDEX_OF lbl (MAP (\bb. bb.bb_label) right.fn_blocks)` >> simp[]
QED

Triviality edge_src_is_block_label:
  fn_cfg_edge fn src dst ==> MEM src (fn_labels fn)
Proof
  simp[fn_cfg_edge_def, fn_labels_def, MEM_MAP] >> metis_tac[]
QED

Triviality backward_edges_append:
  whole.fn_blocks = left.fn_blocks ++ right.fn_blocks /\
  DISJOINT (set (fn_labels left)) (set (fn_labels right)) /\
  fn_cfg_edge whole p q /\ lowering_block_index whole q <= lowering_block_index whole p ==>
  (fn_cfg_edge left p q /\ lowering_block_index left q <= lowering_block_index left p) \/
  (fn_cfg_edge right p q /\ lowering_block_index right q <= lowering_block_index right p) \/
  (fn_cfg_edge right p q /\ MEM q (fn_labels left))
Proof
  strip_tac >>
  `!lbl. lowering_block_index whole lbl =
     if MEM lbl (fn_labels left) then lowering_block_index left lbl
     else LENGTH (fn_labels left) + lowering_block_index right lbl` by
    metis_tac[block_index_append] >>
  `fn_cfg_edge left p q \/ fn_cfg_edge right p q` by
    (fs[fn_cfg_edge_def] >> metis_tac[MEM_APPEND]) >>
  fs[DISJOINT_ALT]
  >- (`MEM p (fn_labels left)` by metis_tac[edge_src_is_block_label] >>
      `lowering_block_index left p < LENGTH (fn_labels left)` by metis_tac[block_index_mem] >>
      Cases_on `MEM q (fn_labels left)` >> fs[] >> decide_tac) >>
  `~MEM p (fn_labels left)` by metis_tac[edge_src_is_block_label] >>
  Cases_on `MEM q (fn_labels left)` >> gvs[]
QED

Triviality num_preds_append_without_edges:
  whole.fn_blocks = left.fn_blocks ++ right.fn_blocks ==>
  ((!p. ~fn_cfg_edge right p q) ==> num_preds whole q = num_preds left q) /\
  ((!p. ~fn_cfg_edge left p q) ==> num_preds whole q = num_preds right q)
Proof
  simp[fn_cfg_edge_def, num_preds_def, block_preds_def, FILTER_APPEND] >>
  strip_tac >> conj_tac >> strip_tac >>
  pop_assum (fn th => simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[th])
QED

Theorem lowering_loop_regions_append:
  whole.fn_blocks = left.fn_blocks ++ right.fn_blocks /\
  DISJOINT (set (fn_labels left)) (set (fn_labels right)) /\
  exposed SUBSET exposed_left /\ exposed SUBSET exposed_right /\
  lowering_loop_regions exposed_left left /\ lowering_loop_regions exposed_right right /\
  (!p q. fn_cfg_edge right p q /\ MEM q (fn_labels left) ==>
     q IN exposed_left /\ lowering_loop_region exposed whole p q) /\
  (!p q. fn_cfg_edge left p q /\ MEM q (fn_labels right) ==> q IN exposed_right) ==>
  lowering_loop_regions exposed whole
Proof
  strip_tac >> simp[lowering_loop_regions_def] >> rpt gen_tac >> strip_tac >>
  drule_all backward_edges_append >> strip_tac
  >- suspend "left"
  >- suspend "right"
  >> metis_tac[]
QED

Resume lowering_loop_regions_append[left]:
  qpat_x_assum `lowering_loop_regions _ left` (strip_assume_tac o REWRITE_RULE [lowering_loop_regions_def]) >>
  first_x_assum drule_all >> simp[lowering_loop_region_def] >> strip_tac >>
  `!x. x IN region ==> MEM x (fn_labels left) /\ x NOTIN exposed_left` by
    fs[SUBSET_DEF, DISJOINT_ALT] >>
  `!a. ~fn_cfg_edge right a q` by metis_tac[] >>
  drule num_preds_append_without_edges >> simp[] >> strip_tac >>
  qexists_tac `region` >>
  fs[fn_labels_def, SUBSET_DEF, DISJOINT_ALT, fn_cfg_edge_def] >>
  metis_tac[MEM_APPEND]
QED

Resume lowering_loop_regions_append[right]:
  qpat_x_assum `lowering_loop_regions _ right` (strip_assume_tac o REWRITE_RULE [lowering_loop_regions_def]) >>
  first_x_assum drule_all >> simp[lowering_loop_region_def] >> strip_tac >>
  `!x. x IN region ==> MEM x (fn_labels right) /\ x NOTIN exposed_right` by
    fs[SUBSET_DEF, DISJOINT_ALT] >>
  `!a. ~fn_cfg_edge left a q` by metis_tac[] >>
  drule num_preds_append_without_edges >> simp[] >> strip_tac >>
  qexists_tac `region` >>
  fs[fn_labels_def, SUBSET_DEF, DISJOINT_ALT, fn_cfg_edge_def] >>
  metis_tac[MEM_APPEND]
QED

Finalise lowering_loop_regions_append

Theorem lowering_loop_region_from_blocks:
  whole.fn_blocks = preheader :: (body_blocks ++ [latch]) /\
  bb_succs preheader = [header] /\ bb_succs latch = [header] /\
  MEM header (MAP (\bb. bb.bb_label) body_blocks) /\
  (!bb. MEM bb body_blocks ==> ~MEM header (bb_succs bb)) /\
  DISJOINT (latch.bb_label INSERT set (MAP (\bb. bb.bb_label) body_blocks)) exposed ==>
  lowering_loop_region exposed whole latch.bb_label header
Proof
  strip_tac >> simp[lowering_loop_region_def] >> conj_tac
  >- (`FILTER (\bb. MEM header (bb_succs bb)) body_blocks = []` by
        simp[FILTER_EQ_NIL, EVERY_MEM] >>
      simp[num_preds_def, block_preds_def, FILTER_APPEND]) >>
  qexists_tac `latch.bb_label INSERT set (MAP (\bb. bb.bb_label) body_blocks)` >>
  fs[fn_labels_def, fn_cfg_edge_def, SUBSET_DEF, MAP_APPEND] >>
  rpt strip_tac >> gvs[MEM_MAP] >> metis_tac[]
QED

Theorem lowering_loop_regions_close:
  whole.fn_blocks = prefix.fn_blocks ++ [latch] /\
  ~MEM latch.bb_label (fn_labels prefix) /\
  latch.bb_label <> header /\ bb_succs latch = [header] /\
  lowering_loop_regions (header INSERT exposed) prefix /\
  lowering_loop_region exposed whole latch.bb_label header ==>
  lowering_loop_regions exposed whole
Proof
  strip_tac >> irule lowering_loop_regions_append >>
  map_every qexists_tac [`header INSERT exposed`,`UNIV`,`prefix`,
    `whole with fn_blocks := [latch]`] >>
  simp[fn_labels_def, fn_cfg_edge_def, lowering_loop_regions_def, lowering_block_index_def,
       INDEX_OF_CONS, INDEX_OF_NIL, SUBSET_DEF] >>
  fs[fn_labels_def, fn_cfg_edge_def, lowering_loop_regions_def]
QED

Triviality opening_blocks_have_no_backward_edge:
  fn.fn_blocks = [preheader;head] /\ preheader.bb_label <> head.bb_label /\
  bb_succs preheader = [head.bb_label] /\
  ~MEM preheader.bb_label (bb_succs head) /\ ~MEM head.bb_label (bb_succs head) ==>
  lowering_loop_regions exposed fn
Proof
  simp[lowering_loop_regions_def, fn_cfg_edge_def, DISJ_IMP_THM, FORALL_AND_THM, PULL_EXISTS] >>
  rpt strip_tac >> gvs[lowering_block_index_def, fn_labels_def, INDEX_OF_CONS, INDEX_OF_NIL] >>
  `q <> preheader.bb_label /\ q <> bb.bb_label` by metis_tac[] >> gvs[]
QED

Theorem lowering_loop_regions_enclose_child:
  whole.fn_blocks = preheader :: head :: (child.fn_blocks ++ [latch]) /\
  ALL_DISTINCT (fn_labels whole) /\
  bb_succs preheader = [head.bb_label] /\
  bb_succs head = [body_label;exit_label] /\
  ~MEM preheader.bb_label (bb_succs head) /\ ~MEM head.bb_label (bb_succs head) /\
  bb_succs latch = [head.bb_label] /\
  (!bb. MEM bb child.fn_blocks ==>
    ~MEM preheader.bb_label (bb_succs bb) /\ ~MEM head.bb_label (bb_succs bb)) /\
  DISJOINT (head.bb_label INSERT latch.bb_label INSERT set (fn_labels child)) exposed /\
  lowering_loop_regions (head.bb_label INSERT body_label INSERT exit_label INSERT exposed) child ==>
  lowering_loop_regions exposed whole
Proof
  strip_tac >>
  qabbrev_tac `prefix = whole with fn_blocks := preheader :: head :: child.fn_blocks` >>
  qabbrev_tac `opening = whole with fn_blocks := [preheader;head]` >>
  `lowering_loop_region exposed whole latch.bb_label head.bb_label` by
    (irule lowering_loop_region_from_blocks >>
     fs[fn_labels_def, DISJOINT_INSERT, DISJ_IMP_THM, FORALL_AND_THM] >>
     qpat_x_assum `~MEM head.bb_label (bb_succs head)` mp_tac >> simp[]) >>
  `preheader.bb_label <> head.bb_label /\ latch.bb_label <> head.bb_label /\
   latch.bb_label <> preheader.bb_label /\ ~MEM latch.bb_label (fn_labels child) /\
   ~MEM preheader.bb_label (fn_labels child) /\ ~MEM head.bb_label (fn_labels child)` by
    (qpat_x_assum `ALL_DISTINCT (fn_labels whole)` mp_tac >>
     simp[fn_labels_def, MAP_APPEND, ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  irule lowering_loop_regions_close >>
  qexistsl [`head.bb_label`,`latch`,`prefix`] >>
  simp[Abbr `prefix`, fn_labels_def] >> conj_tac >- fs[fn_labels_def] >>
  irule lowering_loop_regions_append >>
  map_every qexists_tac [`UNIV`,`head.bb_label INSERT body_label INSERT exit_label INSERT exposed`,
                         `opening`,`child`] >>
  simp_tac (srw_ss()) [Abbr `opening`, SUBSET_DEF, fn_labels_def, fn_cfg_edge_def] >>
  rpt (conj_tac >- (rpt strip_tac >> gvs[DISJOINT_ALT'] >> metis_tac[])) >>
  fs[fn_labels_def] >> irule opening_blocks_have_no_backward_edge >>
  qexistsl [`head`,`preheader`] >> simp[]
QED

Theorem lowering_loop_regions_segment_first_repeat:
  lowering_loop_regions exposed whole /\
  whole.fn_blocks = pre ++ segment.fn_blocks ++ post /\
  (!src entry. fn_entry_label segment = SOME entry ==> ~fn_cfg_edge segment src entry) /\
  (!entry. fn_entry_label segment = SOME entry ==> entry IN exposed) ==>
  !lbl. fn_first_repeat_label segment lbl ==> num_preds segment lbl = 2
Proof
  strip_tac >> rpt strip_tac >>
  irule block_segment_first_repeat_preds >> simp[] >>
  map_every qexists_tac [`post`,`pre`,`lowering_block_index whole`,`whole`] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `lowering_loop_regions _ _` (strip_assume_tac o REWRITE_RULE [lowering_loop_regions_def]) >>
  first_x_assum drule_all >> simp[lowering_loop_region_def] >> strip_tac >>
  simp[] >> qexists_tac `\x. x IN region` >> fs[DISJOINT_ALT] >> metis_tac[]
QED

Theorem lowering_loop_regions_same_labels:
  fn_labels next = fn_labels prev /\ ALL_DISTINCT (fn_labels prev) /\
  (!p q. fn_cfg_edge next p q /\ MEM q (fn_labels next) ==> fn_cfg_edge prev p q) /\
  lowering_loop_regions exposed prev ==>
  lowering_loop_regions exposed next
Proof
  strip_tac >>
  `lowering_block_index next = lowering_block_index prev` by
    simp[FUN_EQ_THM, lowering_block_index_def] >>
  fs[lowering_loop_regions_def] >> rpt strip_tac >>
  `MEM p (fn_labels next)` by metis_tac[edge_src_is_block_label] >>
  `lowering_block_index next p < LENGTH (fn_labels next)` by
    metis_tac[block_index_mem] >>
  `lowering_block_index next q < LENGTH (fn_labels next)` by
    (qpat_x_assum `lowering_block_index next p < _` mp_tac >> simp[] >> decide_tac) >>
  `MEM q (fn_labels next)` by metis_tac[block_index_mem] >>
  `fn_cfg_edge prev p q` by metis_tac[] >>
  qpat_x_assum `!p q. _ ==> lowering_loop_region _ prev p q` drule_all >>
  simp[lowering_loop_region_def] >> strip_tac >>
  conj_tac
  >- (irule LESS_EQ_TRANS >> qexists_tac `num_preds prev q` >> simp[] >>
      irule num_preds_same_labels_mono >> metis_tac[]) >>
  qexists_tac `region` >> fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem lowering_loop_regions_prefix:
  whole.fn_blocks = prefix.fn_blocks ++ suffix /\ lowering_loop_regions exposed whole ==>
  lowering_loop_regions exposed prefix
Proof
  strip_tac >>
  `!l. MEM l (fn_labels prefix) ==>
    lowering_block_index whole l = lowering_block_index prefix l` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`whole` |-> `whole`,`left` |-> `prefix`,
       `right` |-> `whole with fn_blocks := suffix`,`lbl` |-> `l`] block_index_append) >>
     simp[]) >>
  `!p q. fn_cfg_edge prefix p q ==> fn_cfg_edge whole p q` by
    (simp[fn_cfg_edge_def] >> metis_tac[MEM_APPEND]) >>
  simp[lowering_loop_regions_def] >> rpt strip_tac >>
  `MEM p (fn_labels prefix)` by metis_tac[edge_src_is_block_label] >>
  `lowering_block_index prefix p < LENGTH (fn_labels prefix)` by
    metis_tac[block_index_mem] >>
  `MEM q (fn_labels prefix)` by metis_tac[block_index_mem, LESS_EQ_LESS_TRANS] >>
  `lowering_loop_region exposed whole p q` by
    (fs[lowering_loop_regions_def] >> metis_tac[]) >>
  fs[lowering_loop_region_def] >>
  conj_tac
  >- (irule LESS_EQ_TRANS >> qexists_tac `num_preds whole q` >>
      simp[num_preds_def, block_preds_def, FILTER_APPEND]) >>
  qexists_tac `region INTER set (fn_labels prefix)` >>
  fs[SUBSET_DEF, DISJOINT_ALT] >> metis_tac[edge_src_is_block_label]
QED

Theorem lowering_loop_regions_retarget_last:
  prev.fn_blocks = blocks ++ [old] /\ next.fn_blocks = blocks ++ [last] /\
  old.bb_label = last.bb_label /\ ALL_DISTINCT (fn_labels prev) /\
  (!q. MEM q (bb_succs last) /\ MEM q (fn_labels prev) ==> MEM q (bb_succs old)) /\
  lowering_loop_regions exposed prev ==>
  lowering_loop_regions exposed next
Proof
  strip_tac >> irule lowering_loop_regions_same_labels >>
  qexists_tac `prev` >>
  gvs[fn_labels_def, fn_cfg_edge_def, MAP_APPEND, MEM_APPEND] >> metis_tac[]
QED

Theorem lowering_loop_regions_exposed_subset:
  exposed SUBSET protected /\ lowering_loop_regions protected fn ==>
  lowering_loop_regions exposed fn
Proof
  rw[lowering_loop_regions_def] >> first_x_assum drule_all >>
  simp[lowering_loop_region_def] >> strip_tac >> simp[] >>
  qexists_tac `region` >> fs[SUBSET_DEF, DISJOINT_ALT] >> metis_tac[]
QED

Triviality edge_rows_labels:
  MAP (\bb. (bb.bb_label, bb_succs bb)) fn.fn_blocks = rows ==>
  fn_labels fn = MAP FST rows
Proof
  strip_tac >> qpat_x_assum `MAP _ _ = rows` (SUBST1_TAC o SYM) >>
  simp[fn_labels_def, combinTheory.o_DEF, MAP_MAP_o]
QED

Triviality edge_rows_cfg_edge:
  MAP (\bb. (bb.bb_label, bb_succs bb)) fn.fn_blocks = rows ==>
  !p q. fn_cfg_edge fn p q <=> ?ts. MEM (p,ts) rows /\ MEM q ts
Proof
  strip_tac >> gen_tac >> gen_tac >>
  qpat_x_assum `MAP _ _ = rows` (SUBST1_TAC o SYM) >>
  simp[fn_cfg_edge_def, MEM_MAP] >> metis_tac[]
QED

Triviality edge_rows_num_preds:
  MAP (\bb. (bb.bb_label, bb_succs bb)) fn.fn_blocks = rows ==>
  !q. num_preds fn q = LENGTH (FILTER (\row. MEM q (SND row)) rows)
Proof
  strip_tac >> gen_tac >>
  qpat_x_assum `MAP _ _ = rows` (SUBST1_TAC o SYM) >>
  simp[num_preds_def, block_preds_def, FILTER_MAP, combinTheory.o_DEF]
QED

val edge_rows_tac =
  strip_tac >> drule edge_rows_labels >> strip_tac >>
  drule edge_rows_cfg_edge >> strip_tac >> drule edge_rows_num_preds >> strip_tac >>
  fs[lowering_loop_regions_def, lowering_block_index_def, LEFT_AND_OVER_OR,
     RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  rpt gen_tac >> strip_tac >> gvs[INDEX_OF_CONS, INDEX_OF_NIL] >>
  simp[lowering_loop_region_def];

Theorem lowering_loop_regions_three_block_loop:
  MAP (\bb. (bb.bb_label, bb_succs bb)) fn.fn_blocks =
    [(pre_label,[head_label]); (head_label,[body_label;exit_label]); (body_label,[head_label]); (exit_label,[])] /\
  ALL_DISTINCT [pre_label;head_label;body_label;exit_label] /\ head_label NOTIN exposed /\ body_label NOTIN exposed ==>
  lowering_loop_regions exposed fn
Proof
  edge_rows_tac >> qexists_tac `{head_label;body_label}` >>
  gvs[SUBSET_DEF, DISJOINT_INSERT, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >> metis_tac[]
QED

Theorem lowering_loop_regions_uint2str_rows:
  MAP (\bb. (bb.bb_label, bb_succs bb)) fn.fn_blocks =
    [(pre_label,[check_label]); (check_label,[head_label;zero_label]);
     (head_label,[body_label;done_label]); (body_label,[head_label]);
     (zero_label,[exit_label]); (done_label,[exit_label]); (exit_label,[])] /\
  ALL_DISTINCT [pre_label;check_label;head_label;body_label;zero_label;done_label;exit_label] /\
  head_label NOTIN exposed /\ body_label NOTIN exposed ==>
  lowering_loop_regions exposed fn
Proof
  edge_rows_tac >> qexists_tac `{head_label;body_label}` >>
  gvs[SUBSET_DEF, DISJOINT_INSERT, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >> metis_tac[]
QED

Theorem lowering_loop_regions_membership_rows:
  MAP (\bb. (bb.bb_label, bb_succs bb)) fn.fn_blocks =
    [(pre_label,[entry_label]); (entry_label,[head_label]); (head_label,[body_label;exit_label]);
     (body_label,[incr_label;found_label]); (found_label,[exit_label]);
     (incr_label,[head_label]); (exit_label,[])] /\
  ALL_DISTINCT [pre_label;entry_label;head_label;body_label;found_label;incr_label;exit_label] /\
  head_label NOTIN exposed /\ body_label NOTIN exposed /\ incr_label NOTIN exposed ==>
  lowering_loop_regions exposed fn
Proof
  edge_rows_tac >> qexists_tac `{head_label;body_label;incr_label}` >>
  gvs[SUBSET_DEF, DISJOINT_INSERT, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >> metis_tac[]
QED
