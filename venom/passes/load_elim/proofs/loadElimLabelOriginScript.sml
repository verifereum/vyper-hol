Theory loadElimLabelOrigin
Ancestors
  loadElimRoundNames loadElimRoundStructure loadElimPhiCapture
  loadElimOriginHelpers loadElimSupportHelpers loadElimDefs
  dfAnalyzeProofs cfgDefs venomInst venomWf venomWfProps passTransform
  passSharedDefs list rich_list indexedLists finite_map

Triviality le_phi_pairs_label_member:
  !pairs. MEM (Label l) (mk_phi_ops_from_pairs pairs) <=> MEM l (MAP FST pairs)
Proof
  Induct >> simp[mk_phi_ops_from_pairs_def] >>
  Cases_on `h` >> simp[mk_phi_ops_from_pairs_def]
QED

Triviality le_collected_phi_label_source:
  MEM pa (FST (collect_phi_actions su m ctx (cfg_analyze original) result original fn)) /\
  MEM (Label l) pa.pa_phi_ops ==> MEM l (fn_labels original)
Proof
  strip_tac >> drule collect_phi_actions_member >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  fs[le_phi_pairs_label_member] >>
  qmatch_asmsub_abbrev_tac `MEM l (cfg_preds_of (cfg_analyze original) join)` >>
  qspecl_then [`original`, `join`] mp_tac preds_subset_fn_labels >>
  simp[EVERY_MEM] >> disch_then (qspec_then `l` mp_tac) >> simp[]
QED

Triviality le_point_singleton_label_source:
  wf_function fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl n)) k =
    SOME [Label l] ==>
  ?i. MEM i (fn_insts fn) /\ MEM (Label l) i.inst_operands
Proof
  strip_tac >> drule_all le_analyze_all_point_supported >>
  disch_then (qspec_then `ctx` mp_tac) >>
  simp[le_lattice_supported_def] >> strip_tac >>
  first_x_assum drule >>
  simp[le_generated_operands_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality le_inst_label_source:
  MEM (Label l) (load_elim_inst ctx actions ll i).inst_operands ==>
  MEM (Label l) i.inst_operands \/
  ?k. FLOOKUP (unwrap_load_lattice ll) k = SOME [Label l]
Proof
  strip_tac >> Cases_on `load_elim_inst ctx actions ll i = i` >- gvs[] >>
  drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx`, `actions`] mp_tac) >>
  simp[] >> strip_tac >> gvs[mk_assign_inst_def, mk_nop_inst_def] >>
  metis_tac[]
QED

Triviality le_round_label_absent:
  wf_function original /\ fn_labels fn = fn_labels original /\
  ~MEM l (fn_labels original) /\
  EVERY (\i. ~MEM (Label l) i.inst_operands) (fn_insts original) /\
  EVERY (\i. ~MEM (Label l) i.inst_operands) (fn_insts fn) ==>
  EVERY (\i. ~MEM (Label l) i.inst_operands)
    (fn_insts (FST (load_elim_one su ctx (cfg_analyze original)
      (load_analyze snapshot original) original fn)))
Proof
  strip_tac >>
  qabbrev_tac `result = load_analyze snapshot original` >>
  qabbrev_tac `round_id = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)` >>
  qabbrev_tac `collected =
    collect_phi_actions su round_id ctx (cfg_analyze original) result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (fn th => assume_tac (MATCH_MP le_collected_block_bodies (SYM th)) >>
              mp_tac (SYM th)) >>
  simp[load_elim_one_def] >>
  qpat_x_assum `result = _` (fn result_eq =>
    PURE_REWRITE_TAC [SYM result_eq] >>
    qpat_x_assum `round_id = _` (fn id_eq =>
      PURE_REWRITE_TAC [SYM id_eq] >>
      disch_then (fn receipt =>
        assume_tac (SIMP_RULE (srw_ss()) [receipt]
          (GENL [Term `pa:phi_action`] (Q.INST [`m` |-> `round_id`]
            le_collected_phi_label_source))) >>
        simp[receipt, function_map_transform_def]) >>
      assume_tac id_eq) >>
    assume_tac result_eq) >>
  fs[fn_insts_def, fn_insts_blocks_flat, EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS,
     load_elim_block_def, load_phi_prepend_def] >>
  rpt strip_tac >> drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[MEM_APPEND]
  >- (drule phis_for_block_member >> strip_tac >> gvs[] >> metis_tac[])
  >- (drule MEM_TAKE >> strip_tac >> metis_tac[]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  rename1 `MEM pair (MAPi _ _)` >> PairCases_on `pair` >>
  gvs[MEM_MAPi] >>
  rename1 `MEM (Label l) (load_elim_inst _ _ (df_at _ _ _ n) _).inst_operands` >>
  rename1 `MEM bb fn.fn_blocks` >>
  drule_all le_round_current_label_lookup >> strip_tac >> fs[] >>
  qmatch_asmsub_abbrev_tac `EL n suffix` >>
  `MEM (EL n suffix) bb.bb_instructions` by
    (qunabbrev_tac `suffix` >>
     irule MEM_DROP_IMP >>
     qexists_tac `LENGTH bb.bb_instructions - LENGTH orig.bb_instructions` >>
     irule EL_MEM >> simp[LENGTH_DROP]) >>
  `n <= LENGTH orig.bb_instructions` by
    (fs[Abbr `suffix`, LENGTH_DROP] >> decide_tac) >>
  drule le_inst_label_source >> strip_tac >- metis_tac[] >>
  drule_all le_point_singleton_label_source >>
  simp[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

Theorem le_supplied_label_absent:
  wf_function fn /\ ~MEM l (fn_labels fn) /\
  EVERY (\i. ~MEM (Label l) i.inst_operands) (fn_insts fn) ==>
  EVERY (\i. ~MEM (Label l) i.inst_operands)
    (fn_insts (FST (load_elim_function_supplied su fn)))
Proof
  strip_tac >>
  PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, pairTheory.UNCURRY] >>
  BETA_TAC >>
  ntac 5 (irule le_round_label_absent >> simp[])
QED
