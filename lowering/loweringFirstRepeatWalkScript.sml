Theory loweringFirstRepeatWalk
Ancestors
  firstRepeatCfg cfgTransform venomWf venomWfProps venomInst
  list rich_list arithmetic

Theorem path_to_single_entry_region:
  !path. is_fn_path func path /\ path <> [] /\
    ~inside (HD path) /\ inside (LAST path) /\
    (!src dst. fn_cfg_edge func src dst /\ inside dst /\ dst <> header ==>
       inside src) ==>
    MEM header path
Proof
  Induct using SNOC_INDUCT >> simp[] >> rpt strip_tac >>
  Cases_on `path = []` >> gvs[] >>
  Cases_on `x = header` >> simp[MEM_SNOC] >>
  `fn_cfg_edge func (LAST path) x` by metis_tac[is_fn_path_last_edge] >>
  `inside (LAST path)` by metis_tac[] >>
  `is_fn_path func path` by metis_tac[is_fn_path_init] >>
  `HD (SNOC x path) = HD path` by (Cases_on `path` >> gvs[SNOC]) >>
  metis_tac[]
QED

Triviality label_rank_on_distinct_path:
  !path. is_fn_path func path /\ path <> [] /\ HD path = entry /\
    ALL_DISTINCT path /\
    (!src dst p. fn_cfg_edge func src dst /\ (rank dst : num) <= rank src /\
       is_fn_path func p /\ p <> [] /\ HD p = entry /\ LAST p = src ==>
       MEM dst p) ==>
    !lbl. MEM lbl path ==> rank lbl <= rank (LAST path)
Proof
  Induct using SNOC_INDUCT >- simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `path = []` >- gvs[SNOC, MEM_SNOC] >>
  `HD (SNOC x path) = HD path` by (Cases_on `path` >> gvs[SNOC]) >>
  `is_fn_path func path` by metis_tac[is_fn_path_init] >>
  `fn_cfg_edge func (LAST path) x` by metis_tac[is_fn_path_last_edge] >>
  `ALL_DISTINCT path /\ ~MEM x path` by gvs[ALL_DISTINCT_SNOC] >>
  `rank (LAST path) < rank x` by metis_tac[NOT_LESS] >>
  simp[MEM_SNOC] >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `!lbl. MEM lbl path ==> _` (qspec_then `lbl` mp_tac) >>
  simp[] >> decide_tac
QED

Theorem first_repeat_label_closing_edge:
  fn_first_repeat_label func lbl /\
  (!src dst path. fn_cfg_edge func src dst /\ (rank dst : num) <= rank src /\
     is_fn_path func path /\ path <> [] /\ fn_entry_label func = SOME (HD path) /\
     LAST path = src ==>
     MEM dst path) ==>
  ?src. fn_cfg_edge func src lbl /\ rank lbl <= rank src
Proof
  strip_tac >>
  qpat_x_assum `fn_first_repeat_label _ _`
    (strip_assume_tac o REWRITE_RULE [fn_first_repeat_label_def]) >>
  qabbrev_tac `path = entry :: tail` >>
  `path <> [] /\ HD path = entry` by simp[Abbr `path`] >>
  `is_fn_path func (SNOC lbl path)` by simp[SNOC_APPEND] >>
  `is_fn_path func path` by metis_tac[is_fn_path_init] >>
  qexists_tac `LAST path` >>
  conj_tac >- metis_tac[is_fn_path_last_edge] >>
  mp_tac (Q.SPEC `path`
    (Q.INST [`func` |-> `func`, `rank` |-> `rank`, `entry` |-> `entry`]
       label_rank_on_distinct_path)) >>
  impl_tac >- (simp[] >> metis_tac[]) >> simp[]
QED

Theorem first_repeat_preds_from_block_order:
  (!src dst. fn_cfg_edge func src dst /\ (rank dst : num) <= rank src ==>
     num_preds func dst = 2 /\
     ?inside. inside src /\
       (!entry. fn_entry_label func = SOME entry ==> ~inside entry) /\
       (!p q. fn_cfg_edge func p q /\ inside q /\ q <> dst ==> inside p)) ==>
  !lbl. fn_first_repeat_label func lbl ==> num_preds func lbl = 2
Proof
  strip_tac >> rpt strip_tac >>
  `?src. fn_cfg_edge func src lbl /\ rank lbl <= rank src` by
    (irule first_repeat_label_closing_edge >> simp[] >>
     rpt strip_tac >>
     qpat_x_assum `!src dst. _` (qspecl_then [`LAST path`, `dst`] mp_tac) >>
     simp[] >> strip_tac >>
     irule path_to_single_entry_region >> simp[] >>
     qexistsl [`func`, `inside`] >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED
