Theory o2WalkSimplifyCfgShape
Ancestors
  o2ScfgDjumpRoundPhi o2ScfgDjumpRoundShape o2ScfgDjumpBypassShape
  o2ScfgDjumpPhiFixups simplifyCfgBypassShape simplifyCfgGraphShape
  simplifyCfgRetpc simplifyCfgBypassDataflow simplifyCfgPhiLabels simplifyCfgPhiRepair
  simplifyCfgStruct simplifyCfgWfssa simplifyCfgChainDataflow
  simplifyCfgInvariant simplifyCfgLabelProps simplifyCfgReferences
  simplifyCfgDefs simplifyCfgShape simplifyCfgCollapseShape
  cfgWf cfgTransform fmpStepStructural o2UnitShapeDefs unitShapeDefs
  venomWf venomInst stackPlanTypes unitLabelMapIdentity list

val distinct_phis = ``\f.
  !i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==>
      ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))``;

val shape_core = ``\e f.
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  (HD f.fn_blocks).bb_label = e /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  ^distinct_phis f /\ retpc_shape_ok f``;

val collapse_inv = ``\e f.
  ^shape_core e f /\ all_reachable f /\ fn_phi_labels_preds f``;

val chain_image = ``\f a b. f with fn_blocks :=
  update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b)
      (remove_block b.bb_label f.fn_blocks)) (bb_succs (merge_blocks a b))``;

Theorem reachable_identity[local]:
  wf_function f /\ fn_inst_wf f /\ all_reachable f /\ fn_phi_labels_preds f ==>
  reachable_fn f = f
Proof
  strip_tac >> irule retpc_normalized_reachable_identity >>
  fs[all_reachable_def, fn_phi_labels_preds_def, GSYM pred_labels_edge] >>
  metis_tac[]
QED

Theorem fix_reachable_shape[local]:
  ^shape_core e f ==>
  ^collapse_inv e (fix_all_phis (remove_unreachable_blocks f))
Proof
  BETA_TAC >> strip_tac >>
  qabbrev_tac `r = remove_unreachable_blocks f` >>
  `wf_function r /\ fn_inst_wf r /\ first_block_no_preds r /\
   all_reachable r /\ (HD r.fn_blocks).bb_label = e /\
   EVERY o2_label_positions_ok (fn_insts r) /\ ^distinct_phis r` by
    (BETA_TAC >> simp[Abbr `r`] >> rpt conj_tac
     >- metis_tac[remove_unreachable_blocks_wf]
     >- metis_tac[simplifyCfgDefsTheory.remove_unreachable_blocks_fn_inst_wf]
     >- metis_tac[remove_unreachable_blocks_first_block_no_preds]
     >- metis_tac[remove_unreachable_blocks_reachable]
     >- (simp[simplifyCfgPhiRepairTheory.remove_unreachable_blocks_head])
     >- metis_tac[remove_unreachable_blocks_o2_label_positions_ok] >>
     metis_tac[BETA_RULE remove_unreachable_blocks_phi_distinct]) >>
  `retpc_shape_ok (fix_all_phis r)` by
    (simp[Abbr `r`] >> irule retpc_initial_shape >> simp[]) >>
  simp[] >> rpt conj_tac
  >- metis_tac[fix_all_phis_wf]
  >- metis_tac[fix_all_phis_fn_inst_wf]
  >- metis_tac[fix_all_phis_first_block_no_preds]
  >- (Cases_on `r.fn_blocks` >>
      fs[fix_all_phis_def, fix_phis_in_block_def, wf_function_def, fn_has_entry_def])
  >- metis_tac[fix_all_phis_o2_label_positions_ok]
  >- (mp_tac (Q.INST [`f` |-> `r`] (BETA_RULE fix_all_phis_phi_distinct)) >>
      fs[fn_inst_wf_fn_insts])
  >- metis_tac[fix_all_phis_all_reachable] >>
  metis_tac[fix_all_phis_phi_labels_preds]
QED

Theorem chain_shape[local]:
  ^collapse_inv e f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b ==>
  ^collapse_inv e (^chain_image f a b)
Proof
  BETA_TAC >> strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  qmatch_goalsub_abbrev_tac `wf_function g` >>
  `wf_function g /\ fn_inst_wf g /\ all_reachable g /\
   fn_phi_labels_preds g /\ first_block_no_preds g` by
    (rpt conj_tac
     >- (simp[Abbr `g`] >> irule chain_merge_wf >> simp[])
     >- (simp[Abbr `g`] >> irule chain_merge_fn_inst_wf >> simp[])
     >- (irule chain_merge_all_reachable >> simp[Abbr `g`] >> metis_tac[])
     >- (irule chain_merge_phi_labels_preds >> simp[Abbr `g`] >> metis_tac[]) >>
     simp[Abbr `g`] >> irule chain_merge_first_block_no_preds >> simp[]) >>
  simp[] >> rpt conj_tac
  >- (simp[Abbr `g`] >>
      mp_tac (Q.INST [`fn` |-> `f`, `a` |-> `a`, `b` |-> `b`] chain_merge_entry_label) >> simp[])
  >- (irule chain_merge_o2_label_positions_ok >> simp[Abbr `g`] >> metis_tac[])
  >- (simp[Abbr `g`] >>
      mp_tac (Q.INST [`f` |-> `f`, `a` |-> `a`, `b` |-> `b`]
        (BETA_RULE chain_merge_phi_distinct_relaxed)) >>
      fs[wf_function_def, fn_inst_wf_fn_insts, fn_phi_labels_preds_def, GSYM pred_labels_edge] >>
      metis_tac[]) >>
  `reachable_fn f = f /\ reachable_fn g = g` by metis_tac[reachable_identity] >>
  mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`] retpc_normalized_transport) >>
  impl_tac >| [ALL_TAC, simp[]] >> simp[] >> rpt conj_tac
  >- metis_tac[wf_function_def]
  >- (simp[Abbr `g`] >> metis_tac[BETA_RULE retpc_chain_closure_iff])
  >- (mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`, `a` |-> `a`, `b` |-> `b`]
      (BETA_RULE retpc_chain_return_provenance)) >> simp[Abbr `g`]) >>
  mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`, `a` |-> `a`, `b` |-> `b`]
    (BETA_RULE retpc_chain_data_provenance)) >> simp[Abbr `g`]
QED

Theorem return_label_positions[local]:
  o2_label_positions_ok i /\ MEM i.inst_opcode [RET; RETFMP; DRET] ==>
  EVERY (\op. ~is_label_operand op) i.inst_operands /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> JNZ
Proof
  simp[] >> strip_tac >>
  qpat_x_assum `o2_label_positions_ok i` mp_tac >>
  simp[Once o2_label_positions_ok_def] >> simp[Once label_positions_ok_def]
QED

Theorem bypass_returns[local]:
  wf_function f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  !j. MEM j (fn_insts g) /\ MEM j.inst_opcode [RET; RETFMP; DRET] ==>
    ?i. MEM i (fn_insts f) /\ i.inst_opcode = j.inst_opcode /\
        i.inst_operands = j.inst_operands
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `?out. MEM out g.fn_blocks /\ MEM j out.bb_instructions` by metis_tac[fn_insts_MEM] >>
  drule_all do_merge_jump_block_map >> strip_tac >>
  qpat_x_assum `MEM j out.bb_instructions` mp_tac >>
  simp[MEM_MAP] >> disch_then (qx_choose_then `i` strip_assume_tac) >>
  `i.inst_opcode = j.inst_opcode` by
    (Cases_on `bb.bb_label = a.bb_label` >>
     Cases_on `target = a.bb_label` >> Cases_on `bb.bb_label = target` >>
     Cases_on `is_terminator i.inst_opcode` >>
     gvs[update_phi_bypass_shape] >>
     qmatch_asmsub_abbrev_tac `(canon_jnz_inst k).inst_opcode` >>
     qspec_then `k` mp_tac simplifyCfgBypassShapeTheory.scfg_canon_opcode >>
     simp[Abbr `k`, subst_label_inst_def]) >>
  `MEM i (fn_insts f)` by metis_tac[fn_insts_MEM] >>
  `EVERY (\op. ~is_label_operand op) i.inst_operands /\
   i.inst_opcode <> PHI /\ i.inst_opcode <> JNZ` by metis_tac[EVERY_MEM, return_label_positions] >>
  `subst_label_inst b.bb_label target i = i` by simp[IgnAsm `j = _`, subst_label_inst_no_label_operands] >>
  `j = i` by
    (qpat_x_assum `j = _` mp_tac >>
     simp[simplifyCfgBypassShapeTheory.scfg_canon_non_jnz, update_phi_bypass_non_phi] >>
     rpt IF_CASES_TAC >> simp[update_phi_bypass_non_phi]) >>
  qexists_tac `i` >> fs[IgnAsm `j = if _ then _ else _`]
QED

Theorem bypass_shape[local]:
  ^collapse_inv e f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  lookup_block (HD (bb_succs b)) f.fn_blocks = SOME target /\
  phi_values_agree a.bb_label b.bb_label target.bb_instructions /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  ^collapse_inv e g
Proof
  BETA_TAC >> strip_tac >>
  `MEM a f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `?t. bb_succs b = [t]` by
    (fs[can_bypass_jump_def, num_succs_def, listTheory.LENGTH_EQ_NUM_compute]) >>
  fs[] >>
  `wf_function g /\ fn_inst_wf g /\ all_reachable g /\
   fn_phi_labels_preds g /\ first_block_no_preds g` by
    (rpt conj_tac
     >- metis_tac[do_merge_jump_wf]
     >- metis_tac[do_merge_jump_fn_inst_wf]
     >- (irule do_merge_jump_all_reachable_jnz >>
         metis_tac[o2_label_positions_ok_jnz_condition_ok])
     >- metis_tac[do_merge_jump_phi_labels_preds_o2] >>
     metis_tac[do_merge_jump_first_block_no_preds]) >>
  simp[] >> rpt conj_tac
  >- metis_tac[do_merge_jump_entry_label]
  >- metis_tac[do_merge_jump_o2_label_positions_ok]
  >- (drule_at (Pat `do_merge_jump _ _ _ _ = _`) (BETA_RULE do_merge_jump_phi_distinct_relaxed) >>
      fs[wf_function_def, fn_inst_wf_fn_insts]) >>
  `reachable_fn f = f /\ reachable_fn g = g` by metis_tac[reachable_identity] >>
  mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`] retpc_normalized_transport) >>
  impl_tac >| [ALL_TAC, simp[]] >> simp[] >> rpt conj_tac
  >- metis_tac[wf_function_def]
  >- (rpt gen_tac >> irule (BETA_RULE retpc_bypass_closure_iff) >> metis_tac[fn_insts_MEM])
  >- (drule_at (Pat `do_merge_jump _ _ _ _ = _`) bypass_returns >> simp[]) >>
  mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`, `a` |-> `a`, `b` |-> `b`,
    `t` |-> `t`, `target` |-> `target`] (BETA_RULE retpc_bypass_data_provenance)) >>
  simp[] >> metis_tac[fn_insts_MEM]
QED

Theorem try_checked_bypass[local]:
  (!f a b target lm g lm'.
     P f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
     lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
     lookup_block (HD (bb_succs b)) f.fn_blocks = SOME target /\
     phi_values_agree a.bb_label b.bb_label target.bb_instructions /\
     do_merge_jump f a b lm = SOME (g,lm') ==> P g) ==>
  !succs f lm a g lm'.
    P f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
    try_bypass f lm a succs = (g,lm',T) ==> P g
Proof
  strip_tac >> Induct >> simp[try_bypass_def] >>
  rpt strip_tac >> gvs[Once try_bypass_def, AllCaseEqs()] >>
  metis_tac[lookup_block_member_label]
QED

Theorem collapse_shape[local]:
  ^collapse_inv e f ==> ^collapse_inv e (FST (collapse_dfs f lm vis lbl))
Proof
  mp_tac (BETA_RULE (Q.SPEC `^collapse_inv e` collapse_property_joint)) >>
  impl_tac
  >- (conj_tac >- metis_tac[BETA_RULE chain_shape] >>
      mp_tac (BETA_RULE (Q.INST [`P` |-> `^collapse_inv e`] try_checked_bypass)) >>
      impl_tac >- (rpt gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE bypass_shape)) >>
      metis_tac[]) >>
  metis_tac[]
QED

Theorem round_shape[local]:
  ^shape_core e f ==> ^collapse_inv e (simplify_cfg_round f)
Proof
  BETA_TAC >> strip_tac >>
  `f.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  Cases_on `fn_entry_label f`
  >- (Cases_on `f.fn_blocks` >> fs[fn_entry_label_def, entry_block_def]) >>
  qabbrev_tac `pre = fix_all_phis (remove_unreachable_blocks f)` >>
  `^collapse_inv e pre` by
    (simp[Abbr `pre`] >> irule (BETA_RULE fix_reachable_shape) >> simp[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  Cases_on `collapse_dfs pre [] [] x` >> PairCases_on `r` >>
  rename1 `collapse_dfs pre [] [] x = (post,lm,vis)` >>
  `^collapse_inv e post` by
    (mp_tac (Q.INST [`f` |-> `pre`, `lm` |-> `[]`, `vis` |-> `[]`,
      `lbl` |-> `x`] (BETA_RULE collapse_shape)) >>
     simp[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  `subst_block_labels_fn lm post = post` by
    (irule phi_preds_subst_block_labels_identity >>
     `EVERY (\x. ~MEM (FST x) (fn_labels post)) lm` by
       (irule collapse_dfs_empty_log_sources_absent >>
        fs[wf_function_def] >> metis_tac[]) >>
     fs[wf_function_def, EVERY_MEM, fn_phi_labels_preds_def,
        GSYM pred_labels_edge, pairTheory.FORALL_PROD] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `Abbrev (pre = _)` (fn th =>
    simp[simplify_cfg_round_def, simplify_cfg_round_with_labels_def,
      GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  irule (BETA_RULE fix_reachable_shape) >> fs[]
QED

Theorem iter_shape[local]:
  !n f. ^collapse_inv e f ==> ^collapse_inv e (FST (simplify_cfg_iter_with_labels n f))
Proof
  Induct >> simp[simplify_cfg_iter_with_labels_def] >>
  rpt gen_tac >> strip_tac >>
  `^collapse_inv e (simplify_cfg_round f)` by
    (BETA_TAC >> irule (BETA_RULE round_shape) >> fs[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  fs[simplify_cfg_round_def] >>
  Cases_on `q.fn_blocks = f.fn_blocks` >> simp[] >>
  Cases_on `simplify_cfg_iter_with_labels n q` >> simp[] >>
  qpat_x_assum `!f. _ ==> (_ /\ _) /\ all_reachable (FST _) /\ _`
    (qspec_then `q` mp_tac) >> simp[]
QED

Theorem round_blocks_update[local]:
  simplify_cfg_round_with_labels f = (g,lm) ==>
  g = f with fn_blocks := g.fn_blocks
Proof
  strip_tac >>
  Cases_on `fn_entry_label f` >- gvs[simplify_cfg_round_with_labels_def] >>
  qabbrev_tac `pre = fix_all_phis (remove_unreachable_blocks f)` >>
  Cases_on `collapse_dfs pre [] [] x` >> PairCases_on `r` >>
  rename1 `collapse_dfs pre [] [] x = (post,rels,vis)` >>
  `pre = f with fn_blocks := pre.fn_blocks` by
    (qunabbrev_tac `pre` >> Cases_on `fn_entry_label f` >>
     simp[fix_all_phis_def, remove_unreachable_blocks_def, ir_function_component_equality]) >>
  `post = pre with fn_blocks := post.fn_blocks` by
    (mp_tac (BETA_RULE (Q.SPEC `\h. h = pre with fn_blocks := h.fn_blocks` collapse_property_joint)) >>
     impl_tac
     >- (conj_tac
         >- (rpt gen_tac >> strip_tac >> fs[ir_function_component_equality]) >>
         mp_tac (BETA_RULE (Q.INST [`P` |-> `\h. h = pre with fn_blocks := h.fn_blocks`]
           try_checked_bypass)) >>
         impl_tac
         >- (rpt gen_tac >> strip_tac >>
             gvs[do_merge_jump_def, AllCaseEqs(), ir_function_component_equality]) >>
         metis_tac[]) >>
     disch_then (mp_tac o Q.SPECL [`pre`, `[]`, `[]`, `x`] o CONJUNCT1) >> simp[]) >>
  qpat_x_assum `simplify_cfg_round_with_labels f = _` mp_tac >>
  qpat_x_assum `Abbrev (pre = _)` (fn th =>
    simp[simplify_cfg_round_with_labels_def,
      GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  Cases_on `rels = []` >> simp[] >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `fix_all_phis (remove_unreachable_blocks h)` >>
  `h = f with fn_blocks := h.fn_blocks` by
    (qunabbrev_tac `h` >> gvs[subst_block_labels_fn_def, ir_function_component_equality]) >>
  Cases_on `fn_entry_label h` >>
  gvs[fix_all_phis_def, remove_unreachable_blocks_def, ir_function_component_equality]
QED

Theorem o2_simplify_cfg_shape_core:
  ^shape_core e f ==> ^collapse_inv e (simplify_cfg_fn f)
Proof
  BETA_TAC >> strip_tac >>
  `f.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `^collapse_inv e (simplify_cfg_round f)` by
    (BETA_TAC >> irule (BETA_RULE round_shape) >> simp[]) >>
  Cases_on `LENGTH f.fn_blocks`
  >- (Cases_on `f.fn_blocks` >> fs[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  fs[simplify_cfg_round_def] >>
  simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def,
       simplify_cfg_iter_with_labels_def] >>
  Cases_on `q.fn_blocks = f.fn_blocks` >> simp[]
  >- (drule round_blocks_update >> simp[] >> strip_tac >> fs[]) >>
  mp_tac (Q.SPECL [`n`, `q`] (BETA_RULE iter_shape)) >>
  Cases_on `simplify_cfg_iter_with_labels n q` >> simp[]
QED
