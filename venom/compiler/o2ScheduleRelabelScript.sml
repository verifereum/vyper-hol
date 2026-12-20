Theory o2ScheduleRelabel
Ancestors
  cfgNormSupplyScan cfgNormDefs cfgNormSupplyProofs simplifyCfgLabelProps
  unitLabelMapIdentity unitLabelMap venomPassDispatcher venomPassSchedule
  venomInst irSupply o2DataLayout o2DataLayoutProofs list rich_list pred_set
  pair sorting o1FnScheduleDecompHelpers venomCompilerWf venomFnScheduleRunner
  o1FnScheduleDecomp fnScheduleRowContract o2DataLabelRefs

Theorem cfg_norm_scan_retains_relabel_targets[local]:
  !bbs snapshot fn s out changed rels t.
    find_and_split_supply snapshot fn s bbs = SOME (out,changed,rels,t) ==>
    list_subset (fn_labels fn) (fn_labels out) /\
    EVERY (\e. MEM (SND e) (fn_labels out)) rels
Proof
  match_mp_tac (BETA_RULE (Q.INST [`P` |->
    `\s fn t out changed rels.
      list_subset (fn_labels fn) (fn_labels out) /\
      EVERY (\e. MEM (SND e) (fn_labels out)) rels`]
    find_and_split_supply_induct)) >>
  simp[list_subset_def, EVERY_MEM] >>
  rpt strip_tac >> drule insert_split_supply_labels >> strip_tac >>
  qpat_assum `!x. MEM x (fn_labels mid) ==> _` match_mp_tac
  >- simp[]
  >- simp[] >>
  `mid.fn_blocks <> []` by (strip_tac >> gvs[fn_labels_def]) >>
  qpat_x_assum `fn_labels mid = _` kall_tac >>
  simp[fn_labels_def, MEM_MAP] >>
  qexists_tac `LAST mid.fn_blocks` >> simp[rich_listTheory.MEM_LAST_NOT_NIL]
QED

Theorem cfg_norm_iter_retains_relabel_targets[local]:
  !n s fn out rels t.
    cfg_norm_iter_supply n s fn = SOME (out,rels,t) ==>
    list_subset (fn_labels fn) (fn_labels out) /\
    EVERY (\e. MEM (SND e) (fn_labels out)) rels
Proof
  Induct >- simp[cfg_norm_iter_supply_def, list_subset_def, EVERY_MEM] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `cfg_norm_round_supply s fn` >- gvs[cfg_norm_iter_supply_def] >>
  PairCases_on `x` >>
  rename1 `cfg_norm_round_supply s fn = SOME (mid,changed,rs,s1)` >>
  `find_and_split_supply fn fn s fn.fn_blocks = SOME (mid,changed,rs,s1)` by
    simp[GSYM cfg_norm_round_supply_def] >>
  drule cfg_norm_scan_retains_relabel_targets >>
  strip_tac >>
  reverse (Cases_on `changed`) >- gvs[cfg_norm_iter_supply_def] >>
  gvs[cfg_norm_iter_supply_def, AllCaseEqs()] >>
  first_x_assum (drule_then strip_assume_tac) >>
  fs[list_subset_def, EVERY_MEM] >> metis_tac[]
QED

Theorem execute_configured_fn_pass_relabel_endpoints:
  execute_configured_fn_pass rp pass observed s fn = SOME out /\
  ALL_DISTINCT (fn_labels fn) /\
  resolve_label_map out.fpo_label_map = SOME resolved /\
  EVERY (\e. MEM (FST e) (fn_labels fn)) (resolved ++ out.fpo_data_relabels) ==>
  EVERY (\e. MEM (FST e) (fn_labels fn) /\
             (MEM (SND e) (fn_labels fn) \/
              MEM (SND e) (fn_labels out.fpo_function)))
    (resolved ++ out.fpo_data_relabels)
Proof
  Cases_on `pass` >> TRY (rename1 `CFP_Simple tag` >> Cases_on `tag`) >>
  simp[execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  fs[resolve_label_map_def, resolve_label_entries_def]
  >- (fs[cfg_norm_function_supply_def] >>
      drule_then strip_assume_tac cfg_norm_iter_retains_relabel_targets >>
      fs[EVERY_MEM] >> metis_tac[])
  >- (`label_map_transition (fn_labels fn) labels (fn_labels fn')` by
        (qpat_assum `simplify_cfg_fn_with_labels fn = _` (fn th =>
          mp_tac (SIMP_RULE std_ss [th, FST, SND]
            (Q.INST [`func` |-> `fn`] simplify_cfg_fn_with_labels_transition))) >>
         simp[]) >>
      fs[label_map_transition_def] >>
      drule_all chronological_label_map_resolves_endpoints >>
      strip_tac >> fs[resolve_label_map_def, EVERY_MEM] >>
      metis_tac[]) >>
  PairCases_on `z` >> gvs[fn_pass_output_def, resolve_label_entries_def]
QED

Theorem scheduled_function_labels_apart:
  ALL_DISTINCT (unit_label_namespace original) /\
  MEM f0 original.cu_context.ctx_functions /\
  MEM g0 original.cu_context.ctx_functions /\ f0 <> g0 /\
  ir_supply_covers_unit early original /\
  (!f l. MEM f fs /\ MEM l (fn_labels f) ==>
     (MEM l (fn_labels f0) \/ ~MEM l early.irs_used_labels) /\
     MEM l late.irs_used_labels) /\
  (!g l. MEM g gs /\ MEM l (fn_labels g) ==>
     MEM l (fn_labels g0) \/ ~MEM l late.irs_used_labels) ==>
  !f g l. MEM f fs /\ MEM g gs /\ MEM l (fn_labels f) ==>
           ~MEM l (fn_labels g)
Proof
  strip_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  `MEM l (fn_labels g0)` by metis_tac[] >>
  `MEM l early.irs_used_labels` by metis_tac[unit_supply_member_label] >>
  `MEM l (fn_labels f0)` by metis_tac[] >>
  metis_tac[unit_distinct_function_labels]
QED

Theorem apply_unit_data_relabels_trajectory_perm:
  LENGTH relss = LENGTH chains /\ PERM relss ordered /\
  (!i j f g l. i < LENGTH chains /\ j < LENGTH chains /\ i <> j /\
     MEM f (EL i chains) /\ MEM g (EL j chains) /\ MEM l (fn_labels f) ==>
     ~MEM l (fn_labels g)) /\
  (!i e. i < LENGTH chains /\ MEM e (EL i relss) ==>
     (?f. MEM f (EL i chains) /\ MEM (FST e) (fn_labels f)) /\
     (?g. MEM g (EL i chains) /\ MEM (SND e) (fn_labels g))) ==>
  apply_unit_data_relabels (FLAT relss) unit =
  apply_unit_data_relabels (FLAT ordered) unit
Proof
  strip_tac >> irule apply_unit_data_relabels_perm >> simp[] >>
  simp[MEM_EL] >> rpt strip_tac >>
  rename1 `xs = EL i relss` >> rename1 `ys = EL j relss` >>
  `i <> j` by metis_tac[] >>
  simp[DISJOINT_DEF, EXTENSION, MEM_MAP, PULL_EXISTS, GSYM MEM_EL] >>
  rpt strip_tac >> metis_tac[]
QED



Theorem relabel_stage_order_owner:
  !n domains by_stage i l.
    ALL_DISTINCT (FLAT domains) /\ i < LENGTH domains /\ MEM l (EL i domains) /\
    (!k. k < n ==>
      LIST_REL (\ls rs. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) rs)
        domains (by_stage k)) ==>
    relabel_label (FLAT (GENLIST (FLAT o by_stage) n)) l =
    relabel_label (FLAT (GENLIST (\k. EL i (by_stage k)) n)) l /\
    MEM (relabel_label (FLAT (GENLIST (\k. EL i (by_stage k)) n)) l) (EL i domains)
Proof
  Induct >- simp[] >>
  rpt gen_tac >> strip_tac >>
  last_x_assum (qspecl_then [`domains`,`by_stage`,`i`,`l`] mp_tac) >>
  impl_tac >- (simp[] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  strip_tac >>
  simp[GENLIST, SNOC_APPEND, relabel_label_append] >>
  qabbrev_tac `l' = relabel_label (FLAT (GENLIST (\k. EL i (by_stage k)) n)) l` >>
  `LIST_REL (\ls rs. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) rs)
     domains (by_stage n)` by simp[] >>
  drule_all relabel_label_flat_owner >>
  simp[] >>
  `EVERY (\e. FST e IN set (EL i domains) /\ SND e IN set (EL i domains))
     (EL i (by_stage n))` by fs[LIST_REL_EL_EQN] >>
  metis_tac[relabel_label_in_set]
QED

Theorem relabel_stage_and_function_order:
  ALL_DISTINCT (FLAT domains) /\
  LIST_REL (\ls steps. LENGTH steps = n /\
    EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) (FLAT steps)) domains traces ==>
  relabel_label (FLAT (GENLIST (\k. FLAT (MAP (EL k) traces)) n)) =
  relabel_label (FLAT (MAP FLAT traces))
Proof
  strip_tac >>
  `!k. k < n ==>
     LIST_REL (\ls rs. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) rs)
       domains (MAP (EL k) traces)` by
    (fs[LIST_REL_EL_EQN, EL_MAP, EVERY_FLAT, EVERY_EL] >> rpt strip_tac >>
     first_x_assum (qspec_then `n'` mp_tac) >> simp[]) >>
  `LIST_REL (\ls rs. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) rs)
     domains (MAP FLAT traces)` by fs[LIST_REL_EL_EQN, EL_MAP] >>
  simp[FUN_EQ_THM] >> gen_tac >>
  rename1 `relabel_label _ l = relabel_label _ l` >>
  Cases_on `MEM l (FLAT domains)`
  >- (`?i. i < LENGTH domains /\ MEM l (EL i domains)` by metis_tac[MEM_FLAT, MEM_EL] >>
      drule_all relabel_label_flat_owner >> strip_tac >>
      qspecl_then [`n`,`domains`,`\k. MAP (EL k) traces`,`i`,`l`]
        mp_tac relabel_stage_order_owner >>
      simp[combinTheory.o_DEF] >>
      `LENGTH domains = LENGTH traces` by fs[LIST_REL_EL_EQN] >>
      simp[EL_MAP] >>
      `LENGTH (EL i traces) = n` by fs[LIST_REL_EL_EQN] >>
      qspec_then `EL i traces` mp_tac GENLIST_ID >> simp[]) >>
  `!i e. i < LENGTH traces /\ MEM e (FLAT (EL i traces)) ==>
      MEM (FST e) (FLAT domains)` by
    (fs[LIST_REL_EL_EQN, EVERY_MEM] >> rpt strip_tac >>
     simp[MEM_FLAT] >> qexists_tac `EL i domains` >> simp[EL_MEM]) >>
  `~MEM l (MAP FST (FLAT (MAP FLAT traces)))` by
    (simp[MEM_MAP, MEM_FLAT, MEM_EL, EL_MAP, PULL_EXISTS] >>
     metis_tac[EL_MEM]) >>
  `~MEM l (MAP FST (FLAT (GENLIST (\k. FLAT (MAP (EL k) traces)) n)))` by
    (strip_tac >>
     qpat_x_assum `MEM l (MAP FST (FLAT (GENLIST _ _)))`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM_MAP, MEM_FLAT, MEM_GENLIST, PULL_EXISTS]) >>
     rename1 `MEM steps traces` >>
     rename1 `MEM e (EL k steps)` >>
     `?i. i < LENGTH traces /\ steps = EL i traces` by
       (qpat_assum `MEM steps traces` (mp_tac o ONCE_REWRITE_RULE [MEM_EL]) >> simp[]) >>
     `LENGTH (EL i traces) = n` by fs[LIST_REL_EL_EQN] >>
     `MEM e (FLAT (EL i traces))` by
       (simp[MEM_FLAT] >> qexists_tac `EL k (EL i traces)` >> gvs[EL_MEM]) >>
     qpat_assum `!i e. i < LENGTH traces /\ _ ==> _`
       (qspecl_then [`i`,`e`] mp_tac) >> gvs[]) >>
  simp[relabel_label_avoids_sources]
QED

Theorem apply_unit_data_relabels_stage_order:
  ALL_DISTINCT (FLAT domains) /\
  LIST_REL (\ls steps. LENGTH steps = n /\
    EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) (FLAT steps)) domains traces ==>
  (apply_unit_data_relabels (FLAT (GENLIST (\k. FLAT (MAP (EL k) traces)) n)) u).cu_data_segment =
  (apply_unit_data_relabels (FLAT (MAP FLAT traces)) u).cu_data_segment
Proof
  strip_tac >> drule_all relabel_stage_and_function_order >>
  simp[apply_unit_data_relabels_items]
QED
