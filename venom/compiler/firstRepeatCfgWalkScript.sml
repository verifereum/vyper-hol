Theory firstRepeatCfgWalk
Ancestors
  firstRepeatCfg cfgTransform venomWf venomWfProps venomInst list rich_list

Theorem fn_first_repeat_label_two_incoming_edges:
  fn_first_repeat_label func lbl /\
  (!src entry. fn_entry_label func = SOME entry ==> ~fn_cfg_edge func src entry) ==>
  ?p q. p <> q /\ fn_cfg_edge func p lbl /\ fn_cfg_edge func q lbl
Proof
  strip_tac >>
  qpat_x_assum `fn_first_repeat_label _ _`
    (strip_assume_tac o REWRITE_RULE [fn_first_repeat_label_def]) >>
  qabbrev_tac `path = entry :: tail` >>
  `path <> []` by simp[Abbr `path`] >>
  `fn_cfg_edge func (LAST path) lbl` by
    (irule is_fn_path_last_edge >> simp[SNOC_APPEND]) >>
  `entry <> lbl` by metis_tac[] >>
  qpat_x_assum `MEM lbl path` (strip_assume_tac o ONCE_REWRITE_RULE [MEM_SPLIT]) >>
  rename1 `path = pre ++ lbl :: suffix` >>
  `pre <> []` by (strip_tac >> fs[Abbr `path`]) >>
  `is_fn_path func (pre ++ [lbl])` by
    (`is_fn_path func ((pre ++ [lbl]) ++ (suffix ++ [lbl]))` by fs[] >>
     pop_assum (mp_tac o Q.SPEC `LENGTH ((pre : string list) ++ [lbl])` o
                MATCH_MP is_fn_path_take) >>
     pure_rewrite_tac [TAKE_LENGTH_APPEND] >> simp[]) >>
  `fn_cfg_edge func (LAST pre) lbl` by
    (irule is_fn_path_last_edge >> simp[SNOC_APPEND]) >>
  qexistsl [`LAST pre`, `LAST path`] >> simp[] >>
  `LAST path = LAST (lbl :: suffix)` by
    (qpat_x_assum `path = _` SUBST1_TAC >>
     irule LAST_APPEND_NOT_NIL >> simp[]) >>
  `MEM (LAST (pre : string list)) pre /\
   MEM (LAST (lbl :: suffix)) (lbl :: suffix)` by
    metis_tac[LAST_MEM, NOT_CONS_NIL] >>
  fs[ALL_DISTINCT_APPEND] >> metis_tac[]
QED

Theorem fn_first_repeat_label_num_preds_lower_bound:
  fn_first_repeat_label func lbl /\
  (!src entry. fn_entry_label func = SOME entry ==> ~fn_cfg_edge func src entry) ==>
  2 <= num_preds func lbl
Proof
  strip_tac >> drule_all fn_first_repeat_label_two_incoming_edges >>
  simp[fn_cfg_edge_def] >> strip_tac >> gvs[] >>
  rename1 `p_bb.bb_label <> q_bb.bb_label` >>
  `MEM p_bb (block_preds func lbl) /\ MEM q_bb (block_preds func lbl)` by
    simp[block_preds_def, MEM_FILTER] >>
  simp[num_preds_def] >>
  Cases_on `block_preds func lbl` >- gvs[] >>
  rename1 `block_preds func lbl = head :: remaining` >>
  Cases_on `remaining` >> gvs[]
QED
