Theory cfgNormDjump
Ancestors
  cfgNormSupplySim cfgNormSupplyProofs cfgNormDefs cfgTransform cfgTransformProps
  venomExecSemantics venomExecProofs venomState venomInst venomWf list pred_set
Libs
  stepInstBaseLib

Overload djmp_preds[local] = ``\fn l.
  set (MAP (\bb. bb.bb_label) (FILTER bb_ends_in_djmp (block_preds fn l)))``

Theorem extract_labels_map_label[local,simp]:
  extract_labels (MAP Label ls) = SOME ls
Proof
  Induct_on `ls` >> simp[extract_labels_def]
QED

Theorem step_inst_base_djmp_ok[local]:
  i.inst_opcode = DJMP /\ i.inst_operands = sel :: MAP Label ls ==>
  (step_inst_base i s = OK t <=>
   ?a l. eval_operand sel s = SOME a /\ resolve_label_addr s.vs_labels a = SOME l /\
         MEM l ls /\ t = jump_to l s)
Proof
  simp[stepInstBaseLib.opcode_clause ``DJMP``, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem step_inst_base_djmp_relabel:
  i.inst_opcode = DJMP /\ i.inst_operands = sel :: MAP Label ls /\
  j.inst_opcode = DJMP /\ j.inst_operands = sel' :: MAP Label (MAP move ls) /\
  eval_operand sel s = eval_operand sel' s' /\
  (!l. MEM l ls ==>
       ?a. resolve_label_addr s.vs_labels a = SOME l /\
           resolve_label_addr s'.vs_labels a = SOME (move l)) ==>
  ((?u. step_inst_base i s = OK u) \/ (?u. step_inst_base j s' = OK u) ==>
   ?l. MEM l ls /\ step_inst_base i s = OK (jump_to l s) /\
                   step_inst_base j s' = OK (jump_to (move l) s'))
Proof
  strip_tac >> imp_res_tac step_inst_base_djmp_ok >>
  fs[MEM_MAP, PULL_EXISTS] >>
  strip_tac >>
  rename1 `MEM l ls` >>
  qexists_tac `l` >> simp[] >>
  first_x_assum (qspec_then `l` mp_tac) >> simp[] >>
  strip_tac >>
  metis_tac[resolve_label_addr_some_unique, optionTheory.SOME_11]
QED

Theorem supply_block_image_ends_in_djmp[local]:
  bb_ends_in_djmp (supply_block_image pred target split repls bb) <=>
  bb_ends_in_djmp bb
Proof
  simp[bb_ends_in_djmp_def] >>
  `MAP (\i. i.inst_opcode)
      (supply_block_image pred target split repls bb).bb_instructions =
    MAP (\i. i.inst_opcode) bb.bb_instructions` by
    simp[supply_block_image_opcodes] >>
  Cases_on `bb.bb_instructions = []` >>
  Cases_on `(supply_block_image pred target split repls bb).bb_instructions = []` >>
  fs[] >>
  qpat_x_assum `MAP _ _ = MAP _ _` (mp_tac o AP_TERM ``LAST : opcode list -> opcode``) >>
  simp[LAST_MAP]
QED

Theorem build_split_block_supply_not_djmp[local]:
  build_split_block_supply s pred target = (split,repls,t) ==>
  ~bb_ends_in_djmp split
Proof
  simp[build_split_block_supply_def, bb_ends_in_djmp_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[LAST_APPEND_CONS]
QED

Theorem insert_split_supply_djmp_lookup:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  build_split_block_supply s pred target = (split,repls,t) /\
  insert_split_supply s fn pred target = (out,t) ==>
  ((?bb. lookup_block a out.fn_blocks = SOME bb /\ bb_ends_in_djmp bb) <=>
   (?bb. lookup_block a fn.fn_blocks = SOME bb /\ bb_ends_in_djmp bb))
Proof
  strip_tac >> Cases_on `lookup_block a fn.fn_blocks`
  >- (Cases_on `a = split.bb_label`
      >- (gvs[lookup_block_NONE] >> drule_all insert_split_supply_split_lookup >>
          drule build_split_block_supply_not_djmp >> simp[]) >>
      `~MEM a (fn_labels out)` by
        (drule insert_split_supply_labels >> strip_tac >>
         `split_bb = split` by metis_tac[pairTheory.PAIR_EQ] >>
         gvs[lookup_block_NONE, GSYM fn_labels_def]) >>
      `lookup_block a out.fn_blocks = NONE` by simp[lookup_block_NONE, GSYM fn_labels_def] >>
      simp[]) >>
  rename1 `lookup_block a fn.fn_blocks = SOME bb` >>
  imp_res_tac lookup_block_MEM >> imp_res_tac lookup_block_label >>
  `split.bb_label <> bb.bb_label` by
    (drule_all supply_split_label_not_old >> simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  drule_all insert_split_supply_image_lookup >>
  simp[supply_block_image_ends_in_djmp]
QED

Theorem mem_djmp_pred_labels[local]:
  wf_function fn ==>
  (a IN set (MAP (\bb. bb.bb_label) (FILTER bb_ends_in_djmp (block_preds fn l))) <=>
   fn_cfg_edge fn a l /\
   ?bb. lookup_block a fn.fn_blocks = SOME bb /\ bb_ends_in_djmp bb)
Proof
  strip_tac >> `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  simp[MEM_MAP, MEM_FILTER, block_preds_def] >> eq_tac
  >- (strip_tac >> conj_tac >- metis_tac[fn_cfg_edge_def] >>
      metis_tac[MEM_lookup_block, fn_labels_def]) >>
  strip_tac >> imp_res_tac lookup_block_MEM >> imp_res_tac lookup_block_label >>
  metis_tac[fn_cfg_edge_member_label]
QED

Theorem insert_split_supply_djmp_pred_labels:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  build_split_block_supply s pred target = (split,repls,t) /\
  insert_split_supply s fn pred target = (out,t) ==>
  set (MAP (\bb. bb.bb_label) (FILTER bb_ends_in_djmp (block_preds out l))) =
    if l = split.bb_label then
      if bb_ends_in_djmp pred /\ MEM target.bb_label (bb_succs pred)
      then {pred.bb_label} else {}
    else if l = target.bb_label then
      set (MAP (\bb. bb.bb_label) (FILTER bb_ends_in_djmp (block_preds fn l))) DELETE pred.bb_label
    else set (MAP (\bb. bb.bb_label) (FILTER bb_ends_in_djmp (block_preds fn l)))
Proof
  strip_tac >>
  `wf_function out` by metis_tac[insert_split_supply_wf_function] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `~MEM split.bb_label (fn_labels fn)` by metis_tac[supply_split_label_not_old] >>
  `!a. ~fn_cfg_edge fn a split.bb_label` by
    (fs[wf_function_def, fn_succs_closed_def, fn_cfg_edge_def] >> metis_tac[]) >>
  `~MEM split.bb_label (bb_succs pred)` by metis_tac[fn_cfg_edge_member_label] >>
  `lookup_block pred.bb_label fn.fn_blocks = SOME pred` by
    (irule MEM_lookup_block >> fs[fn_labels_def]) >>
  `split.bb_label <> target.bb_label /\ split.bb_label <> pred.bb_label` by
    (fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  simp[EXTENSION] >> gen_tac >> rename1 `x IN _` >>
  `(?bb. lookup_block x out.fn_blocks = SOME bb /\ bb_ends_in_djmp bb) <=>
   (?bb. lookup_block x fn.fn_blocks = SOME bb /\ bb_ends_in_djmp bb)` by
    (irule insert_split_supply_djmp_lookup >> metis_tac[]) >>
  `~(?bb. lookup_block split.bb_label fn.fn_blocks = SOME bb /\ bb_ends_in_djmp bb)` by
    (`lookup_block split.bb_label fn.fn_blocks = NONE` by simp[lookup_block_NONE, GSYM fn_labels_def] >>
     simp[]) >>
  drule_all insert_split_supply_cfg_edges >>
  disch_then (qspecl_then [`l`,`x`] assume_tac) >>
  Cases_on `l = split.bb_label` >> Cases_on `l = target.bb_label` >>
  Cases_on `x = split.bb_label` >> Cases_on `x = pred.bb_label` >>
  fs[mem_djmp_pred_labels, fn_cfg_edge_member_label, COND_RAND] >> metis_tac[]
QED

Theorem djmp_pred_labels_card:
  wf_function fn ==>
  CARD (set (MAP (\bb. bb.bb_label) (FILTER bb_ends_in_djmp (block_preds fn l)))) =
    LENGTH (FILTER bb_ends_in_djmp (block_preds fn l))
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (FILTER bb_ends_in_djmp (block_preds fn l)))` by
    (simp[block_preds_def] >> irule ALL_DISTINCT_MAP_INJ >>
     fs[wf_function_def, fn_labels_def, MEM_FILTER] >>
     metis_tac[all_distinct_map_mem_inj_cfg, ALL_DISTINCT_MAP, FILTER_ALL_DISTINCT]) >>
  drule ALL_DISTINCT_CARD_LIST_TO_SET >> simp[]
QED

Theorem insert_split_supply_djmp_targets:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  (bb_ends_in_djmp pred ==> djmp_preds fn target.bb_label = {pred.bb_label}) /\
  build_split_block_supply s pred target = (split,repls,t) /\
  insert_split_supply s fn pred target = (out,t) ==>
  !a. {l | a IN djmp_preds out l} =
      IMAGE (\l. if bb_ends_in_djmp pred /\ l = target.bb_label then split.bb_label else l)
            {l | a IN djmp_preds fn l}
Proof
  strip_tac >>
  `~MEM split.bb_label (fn_labels fn)` by metis_tac[supply_split_label_not_old] >>
  `split.bb_label <> target.bb_label` by
    (fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `djmp_preds fn split.bb_label = {}` by
    (simp[block_preds_def, FILTER_EQ_NIL, EVERY_MEM, MEM_FILTER] >>
     fs[wf_function_def, fn_succs_closed_def] >> metis_tac[]) >>
  `~bb_ends_in_djmp pred ==> pred.bb_label NOTIN djmp_preds fn target.bb_label` by
    (`lookup_block pred.bb_label fn.fn_blocks = SOME pred` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     simp[mem_djmp_pred_labels]) >>
  `bb_ends_in_djmp pred ==> MEM target.bb_label (bb_succs pred)` by
    (strip_tac >>
     `pred.bb_label IN djmp_preds fn target.bb_label` by fs[] >>
     `fn_cfg_edge fn pred.bb_label target.bb_label` by metis_tac[mem_djmp_pred_labels] >>
     fs[wf_function_def] >>
     metis_tac[fn_cfg_edge_member_label]) >>
  drule_all insert_split_supply_djmp_pred_labels >> strip_tac >>
  simp[EXTENSION, IN_IMAGE] >> rpt gen_tac >>
  rename1 `a IN (if l = split.bb_label then _ else _) <=> _` >>
  Cases_on `bb_ends_in_djmp pred` >>
  Cases_on `l = split.bb_label` >> Cases_on `l = target.bb_label` >>
  gvs[AllCaseEqs()]
  >- (qpat_x_assum `djmp_preds fn target.bb_label = _`
        (mp_tac o AP_TERM ``($IN) (a:string)``) >>
      simp[RIGHT_AND_OVER_OR, EXISTS_OR_THM]) >>
  Cases_on `a = pred.bb_label` >> gvs[]
QED
