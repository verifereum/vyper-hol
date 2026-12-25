Theory functionInlinerFirstRepeat
Ancestors
  functionInlinerSiteShape o2FunctionInlinerContract o2PassContract
  firstRepeatCfg cfgNormSupplySim simplifyCfgPhiShape simplifyCfgDataflow unitShapeDefs
  cfgTransform venomWf venomWfProps venomInst list rich_list pred_set string

Triviality caller_projection_path:
  inline_cfg_edges caller callee out cut r p ce exit /\
  inline_cfg_namespace caller callee cut r p ce /\
  MEM e (fn_labels caller) ==>
  !xs. xs <> [] /\ HD xs = e /\ is_fn_path out xs ==>
    FILTER (\l. MEM l (fn_labels caller)) xs <> [] /\
    is_fn_path caller (FILTER (\l. MEM l (fn_labels caller)) xs) /\
    LAST (FILTER (\l. MEM l (fn_labels caller)) xs) =
      (if MEM (LAST xs) (fn_labels caller) then LAST xs else cut)
Proof
  strip_tac >> Induct using SNOC_INDUCT >- simp[] >>
  qx_gen_tac `d` >> Cases_on `xs = []`
  >- gvs[SNOC_APPEND, is_fn_path_def] >>
  simp[SNOC_APPEND, HD_APPEND_NOT_NIL, LAST_APPEND,
       SIMP_RULE bool_ss [SNOC_APPEND] supply_path_snoc] >> strip_tac >>
  rename1 `fn_cfg_edge out (LAST xs) d` >>
  Cases_on `MEM d (fn_labels caller)` >> simp[FILTER_APPEND_DISTRIB, LAST_APPEND]
  >- (drule_all inline_cfg_into_caller >>
      disch_then (qspec_then `LAST xs` mp_tac) >>
      simp[GSYM SNOC_APPEND, supply_path_snoc] >> strip_tac >>
      Cases_on `MEM (LAST xs) (fn_labels caller)` >>
      fs[inline_cfg_namespace_def] >>
      metis_tac[inline_cfg_edge_labels]) >>
  fs[] >> Cases_on `MEM (LAST xs) (fn_labels caller)` >> fs[] >>
  qpat_x_assum `inline_cfg_edges _ _ _ _ _ _ _ _` mp_tac >>
  simp[inline_cfg_edges_def] >>
  disch_then (qspec_then `LAST xs` (qspec_then `d` mp_tac)) >>
  fs[inline_cfg_namespace_def, AllCaseEqs()] >>
  metis_tac[inline_cfg_edge_labels]
QED

Triviality caller_first_repeat:
  inline_cfg_edges caller callee out cut r p ce exit /\
  inline_cfg_namespace caller callee cut r p ce /\
  fn_entry_label out = fn_entry_label caller /\
  wf_function caller /\ MEM lbl (fn_labels caller) /\
  fn_first_repeat_label out lbl ==> fn_first_repeat_label caller lbl
Proof
  PURE_REWRITE_TAC [fn_first_repeat_label_def] >> strip_tac >>
  `MEM entry (fn_labels caller)` by
    (Cases_on `caller.fn_blocks` >> fs[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
  mp_tac (Q.INST [`e` |-> `entry`] caller_projection_path) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspec_then `(entry :: tail) ++ [lbl]` mp_tac) >>
  simp[FILTER_APPEND_DISTRIB] >> strip_tac >>
  qexistsl [`entry`, `FILTER (\l. MEM l (fn_labels caller)) tail`] >>
  fs[MEM_FILTER] >> metis_tac[FILTER_ALL_DISTINCT]
QED

Triviality prefix_ending_at_cut:
  inline_cfg_edges caller callee out cut r p ce exit /\
  inline_cfg_namespace caller callee cut r p ce /\
  MEM entry (fn_labels caller) /\ ALL_DISTINCT xs /\
  xs <> [] /\ HD xs = entry /\ LAST xs = cut /\ is_fn_path out xs ==>
  EVERY (\l. MEM l (fn_labels caller)) xs
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  CCONTR_TAC >>
  drule_then strip_assume_tac (iffLR MEM_SPLIT) >>
  rename1 `xs = a ++ l :: b` >>
  `b <> []` by (strip_tac >> gvs[LAST_APPEND, inline_cfg_namespace_def]) >>
  `is_fn_path out (a ++ [l])` by
    (`is_fn_path out ((a ++ [l]) ++ b)` by fs[] >>
     pop_assum (mp_tac o Q.SPEC `LENGTH ((a : string list) ++ [l])` o
                MATCH_MP is_fn_path_take) >>
     PURE_REWRITE_TAC [TAKE_LENGTH_APPEND] >> simp[]) >>
  `HD (a ++ [l]) = entry` by (Cases_on `a` >> gvs[]) >>
  `MEM cut (a ++ [l])` by
    (mp_tac (Q.INST [`e` |-> `entry`, `c_entry` |-> `ce`] inline_cfg_path_projection) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspec_then `a ++ [l]` mp_tac) >>
     simp[LAST_APPEND, FRONT_APPEND] >> strip_tac >>
     imp_res_tac inline_cfg_clone_suffix_cut >> fs[MEM_APPEND]) >>
  fs[ALL_DISTINCT_APPEND, LAST_APPEND_NOT_NIL, inline_cfg_namespace_def] >>
  metis_tac[LAST_MEM]
QED

Triviality path_left:
  is_fn_path f (pre ++ rest) ==> is_fn_path f pre
Proof
  disch_then (mp_tac o Q.SPEC `LENGTH (pre : string list)` o MATCH_MP is_fn_path_take) >>
  PURE_REWRITE_TAC [TAKE_LENGTH_APPEND] >> simp[]
QED

Triviality clone_projection:
  inline_cfg_edges caller callee out cut r p ce exit /\
  inline_cfg_namespace caller callee cut r p ce /\
  MEM entry (fn_labels caller) /\ ALL_DISTINCT xs /\
  xs <> [] /\ HD xs = entry /\ MEM lbl xs /\
  is_fn_path out (xs ++ [lbl]) /\ ~MEM lbl (fn_labels caller) /\
  fn_entry_label callee = SOME ce ==>
  ?k. MEM k (fn_labels callee) /\ lbl = STRCAT p k /\ fn_first_repeat_label callee k
Proof
  strip_tac >> mp_tac (Q.INST [`e` |-> `entry`, `c_entry` |-> `ce`] inline_cfg_path_projection) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspec_then `xs ++ [lbl]` mp_tac) >>
  simp[LAST_APPEND, HD_APPEND_NOT_NIL, FRONT_APPEND] >>
  strip_tac
  >- (qpat_x_assum `inline_cfg_clone_suffix _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [inline_cfg_clone_suffix_def]) >>
      rename1 `xs = pre ++ MAP (STRCAT p) seg` >>
      `EVERY (\l. MEM l (fn_labels caller)) pre` by
        (mp_tac (Q.INST [`xs` |-> `pre`] prefix_ending_at_cut) >>
         `is_fn_path out pre` by
           (qpat_assum `is_fn_path out (xs ++ [_])` mp_tac >> asm_rewrite_tac[] >>
            PURE_ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >> metis_tac[path_left]) >>
         fs[HD_APPEND_NOT_NIL, ALL_DISTINCT_APPEND]) >>
      fs[EVERY_MEM, MEM_APPEND, MEM_MAP, inline_cfg_namespace_def] >>
      `EVERY (\l. MEM l (fn_labels callee)) seg` by
        metis_tac[is_fn_path_member_labels] >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `inline_cfg_clone_suffix _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inline_cfg_clone_suffix_def]) >>
  qpat_x_assum `lbl = STRCAT p _` SUBST_ALL_TAC >>
  rename1 `xs ++ [STRCAT p k] = pre ++ MAP (STRCAT p) seg` >>
  `xs = pre ++ MAP (STRCAT p) (FRONT seg)` by
    (qpat_assum `xs ++ [_] = _` (mp_tac o AP_TERM ``FRONT : string list -> string list``) >>
     simp[FRONT_APPEND, FRONT_APPEND_NOT_NIL, GSYM MAP_FRONT]) >>
  `EVERY (\l. MEM l (fn_labels caller)) pre` by
    (mp_tac (Q.INST [`xs` |-> `pre`] prefix_ending_at_cut) >>
     gvs[HD_APPEND_NOT_NIL, ALL_DISTINCT_APPEND] >> metis_tac[path_left]) >>
  `MEM k (FRONT seg)` by
    (fs[EVERY_MEM, MEM_APPEND, MEM_MAP, stringTheory.STRCAT_11] >> metis_tac[]) >>
  qexists `k` >> simp[fn_first_repeat_label_def] >>
  Cases_on `FRONT seg` >> fs[] >>
  rename1 `FRONT seg = start :: rest` >>
  `seg = (start :: rest) ++ [k]` by metis_tac[APPEND_FRONT_LAST] >>
  gvs[ALL_DISTINCT_APPEND, MEM_MAP, stringTheory.STRCAT_11] >>
  qexists `rest` >> fs[EVERY_MEM] >> metis_tac[ALL_DISTINCT_MAP]
QED

Triviality caller_pred_count:
  inline_cfg_edges caller callee out cut r p ce exit /\
  inline_cfg_namespace caller callee cut r p ce /\
  ALL_DISTINCT (fn_labels caller) /\ ALL_DISTINCT (fn_labels out) /\
  MEM lbl (fn_labels caller) ==> num_preds out lbl <= num_preds caller lbl
Proof
  strip_tac >> simp[num_preds_card] >>
  qabbrev_tac `pick = \x. if x = r then cut else x` >>
  `!x. MEM x (pred_labels out lbl) ==>
        fn_cfg_edge caller (pick x) lbl /\ x <> cut` by
    (drule_all inline_cfg_into_caller >>
     simp[Abbr `pick`, pred_labels_mem, GSYM fn_cfg_edge_def] >>
     fs[inline_cfg_namespace_def] >> rpt strip_tac >> Cases_on `x = r` >>
     fs[] >> metis_tac[inline_cfg_edge_labels]) >>
  `IMAGE pick (set (pred_labels out lbl)) SUBSET set (pred_labels caller lbl)` by
    (simp[SUBSET_DEF, pred_labels_mem, GSYM fn_cfg_edge_def, PULL_EXISTS] >>
     metis_tac[]) >>
  `CARD (IMAGE pick (set (pred_labels out lbl))) = CARD (set (pred_labels out lbl))` by
    (irule CARD_IMAGE_INJ >> simp[Abbr `pick`] >> metis_tac[]) >>
  metis_tac[CARD_SUBSET, FINITE_LIST_TO_SET]
QED

Triviality clone_pred_count:
  inline_cfg_edges caller callee out cut r p ce exit /\
  inline_cfg_namespace caller callee cut r p ce /\
  ALL_DISTINCT (fn_labels callee) /\ ALL_DISTINCT (fn_labels out) /\
  MEM k (fn_labels callee) /\ k <> ce ==>
  num_preds out (STRCAT p k) <= num_preds callee k
Proof
  strip_tac >> simp[num_preds_card] >>
  `set (pred_labels out (STRCAT p k)) SUBSET IMAGE (STRCAT p) (set (pred_labels callee k))` by
    (drule_all inline_cfg_into_clone >>
     simp[SUBSET_DEF, pred_labels_mem, GSYM fn_cfg_edge_def, PULL_EXISTS] >>
     metis_tac[]) >>
  `CARD (IMAGE (STRCAT p) (set (pred_labels callee k))) = CARD (set (pred_labels callee k))` by
    (irule CARD_IMAGE_INJ >> simp[stringTheory.STRCAT_11]) >>
  metis_tac[CARD_SUBSET, FINITE_LIST_TO_SET, IMAGE_FINITE]
QED

Theorem inline_one_site_first_repeat_preds_bounded:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  fn_first_repeat_preds_bounded caller /\ fn_first_repeat_preds_bounded callee ==>
  fn_first_repeat_preds_bounded out
Proof
  strip_tac >> drule_all inline_one_site_cfg_transport_at >> strip_tac >>
  drule_all inline_one_site_local_shape_at >> strip_tac >>
  `wf_function callee /\ wf_function caller /\ first_block_no_preds callee` by
    (fs[inliner_shape_ok_at_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  qabbrev_tac `ce = (HD callee.fn_blocks).bb_label` >>
  `fn_entry_label callee = SOME ce /\ !x. ~fn_cfg_edge callee x ce` by
    (Cases_on `callee.fn_blocks` >>
     gvs[Abbr `ce`, fn_entry_label_def, entry_block_def, wf_function_def,
         fn_has_entry_def, first_block_no_preds_def, fn_cfg_edge_def, EVERY_MEM] >>
     metis_tac[]) >>
  fs[fn_first_repeat_preds_bounded_def] >> rpt strip_tac >>
  Cases_on `MEM lbl (fn_labels caller)`
  >- (imp_res_tac caller_first_repeat >> res_tac >>
      fs[wf_function_def] >>
      imp_res_tac caller_pred_count >> decide_tac) >>
  `?k. MEM k (fn_labels callee) /\ lbl = STRCAT (inline_prefix ist.is_inline_count) k /\
       fn_first_repeat_label callee k` by
    (qpat_assum `fn_first_repeat_label out lbl`
       (strip_assume_tac o REWRITE_RULE [fn_first_repeat_label_def]) >>
     `MEM entry (fn_labels caller)` by
       (Cases_on `caller.fn_blocks` >> gvs[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
     mp_tac (Q.INST [`xs` |-> `entry :: tail`, `cut` |-> `(EL b caller.fn_blocks).bb_label`,
       `r` |-> `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`,
       `p` |-> `inline_prefix ist.is_inline_count`,
       `exit` |-> `\l. ?cb. lookup_block l callee.fn_blocks = SOME cb /\ inline_cfg_returns cb`]
       clone_projection) >>
     asm_rewrite_tac[NOT_CONS_NIL, HD]) >>
  `k <> ce` by
    (strip_tac >> fs[] >>
     qpat_x_assum `fn_first_repeat_label callee ce` mp_tac >>
     simp[fn_first_repeat_label_def, SIMP_RULE bool_ss [SNOC_APPEND] supply_path_snoc]) >>
  fs[wf_function_def] >>
  drule_all clone_pred_count >> res_tac >> decide_tac
QED
