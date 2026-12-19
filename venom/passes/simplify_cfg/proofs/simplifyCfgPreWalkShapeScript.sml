Theory simplifyCfgPreWalkShape
Ancestors
  o2ScfgDjumpRoundPhi o2WalkRetpcFrame simplifyCfgRetpc simplifyCfgWfssa
  simplifyCfgReachuses simplifyCfgInvariant simplifyCfgPhiProps simplifyCfgPhiRepair simplifyCfgLabelProps
  simplifyCfgDefs simplifyCfgStruct simplifyCfgBypassDataflow simplifyCfgChainDataflow
  o1ContractSimplifyCfgSrcStatic cfgWf
  cfgTransform unitShapeDefs venomWf venomInst venomExecProofs list pred_set

Triviality collapse_dfs_pre_walk_entry_reachable:
  scfg_collapse_inv f /\ all_reachable f ==>
  all_reachable (FST (collapse_dfs f lm vis lbl)) /\
  fn_entry_label (FST (collapse_dfs f lm vis lbl)) = fn_entry_label f
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`Q` |-> `\g. scfg_collapse_inv g /\ all_reachable g /\
        fn_entry_label g = fn_entry_label f`]
    collapse_dfs_preserves_predicate)) >>
  impl_tac
  >- (conj_tac >> rpt gen_tac >> strip_tac >> rpt conj_tac
      >- metis_tac[do_merge_jump_collapse_inv]
      >- (fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
          metis_tac[do_merge_jump_all_reachable_jnz])
      >- (fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
          metis_tac[do_merge_jump_entry])
      >- metis_tac[chain_merge_collapse_inv, lookup_block_member_label]
      >- (fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
          metis_tac[chain_merge_all_reachable, lookup_block_member_label]) >>
      fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
      metis_tac[chain_merge_entry, lookup_block_member_label]) >>
  disch_then (qspecl_then [`f`,`lm`,`vis`,`lbl`] mp_tac) >> simp[]
QED

val retpc_returns = ``\f i.
  MEM i.inst_opcode [RET; RETFMP; DRET] ==>
  ?front v. i.inst_operands = front ++ [Var v] /\ retpc_var f v``

Triviality collapse_dfs_pre_walk_returns:
  EVERY (^retpc_returns root) (fn_insts f) ==>
  EVERY (^retpc_returns root) (fn_insts (FST (collapse_dfs f lm vis lbl)))
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `^retpc_returns root`] collapse_dfs_every)) >>
  impl_tac
  >- (rpt conj_tac
      >- (simp[subst_label_inst_def] >> rpt strip_tac >> gvs[subst_label_op_def])
      >- (rpt gen_tac >> Cases_on `i.inst_opcode = PHI` >>
          simp[update_phi_bypass_def]) >>
      rpt gen_tac >> Cases_on `canon_jnz_inst i = i` >> simp[] >>
      drule_then strip_assume_tac simplifyCfgShapeTheory.canon_jnz_inst_changed >> simp[]) >>
  disch_then (qspecl_then [`f`,`lm`,`vis`,`lbl`] mp_tac) >> simp[]
QED

Triviality retpc_after_collapse:
  reachable_fn f = f /\ reachable_fn g = g /\ retpc_shape_ok f /\
  fn_inst_wf g /\ EVERY no_phis g.fn_blocks /\
  set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g)) =
    set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f)) /\
  EVERY (^retpc_returns f) (fn_insts g) ==>
  retpc_shape_ok g
Proof
  BETA_TAC >> strip_tac >>
  `!i. ~is_terminator i.inst_opcode ==>
       (MEM i (fn_insts g) <=> MEM i (fn_insts f))` by
    (qpat_x_assum `set _ = set _` mp_tac >> simp[EXTENSION, MEM_FILTER] >> metis_tac[]) >>
  `!v. retpc_var g v <=> retpc_var f v` by
    (mp_tac (BETA_RULE (Q.INST [`fn` |-> `f`, `dst` |-> `g`] retpc_chain_writers_unchanged)) >>
     impl_tac >- (rpt strip_tac >> first_x_assum irule >> simp[is_terminator_def]) >>
     simp[]) >>
  `!i. MEM i (fn_insts g) ==> i.inst_opcode <> PHI /\
       (i.inst_outputs <> [] ==> MEM i (fn_insts f))` by
    (fs[EVERY_MEM, no_phis_def, fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
     rpt strip_tac >> metis_tac[terminator_no_outputs]) >>
  qpat_x_assum `retpc_shape_ok f`
     (strip_assume_tac o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [retpc_shape_ok_def]) >>
  simp[retpc_shape_ok_def] >> rpt conj_tac
  >- (fs[EVERY_MEM] >> metis_tac[])
  >- (rpt strip_tac >> res_tac) >>
  rpt strip_tac >>
  res_tac >> fs[] >> metis_tac[MEM]
QED

val nonterminators = ``\f. set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f))``

Triviality simplify_cfg_round_pre_walk_fields:
  scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks /\ retpc_shape_ok f ==>
  retpc_shape_ok (FST (simplify_cfg_round_with_labels f)) /\
  fn_entry_label (FST (simplify_cfg_round_with_labels f)) = fn_entry_label f /\
  ^nonterminators (FST (simplify_cfg_round_with_labels f)) SUBSET ^nonterminators f
Proof
  BETA_TAC >> strip_tac >> Cases_on `fn_entry_label f`
  >- simp[simplify_cfg_round_with_labels_def] >>
  rename1 `fn_entry_label f = SOME entry` >>
  qabbrev_tac `clean = remove_unreachable_blocks f` >>
  `EVERY no_phis clean.fn_blocks` by simp[Abbr `clean`, remove_unreachable_blocks_no_phi] >>
  `fix_all_phis clean = clean` by simp[fix_all_phis_no_phi_identity] >>
  `scfg_collapse_inv clean` by metis_tac[repair_reachable_collapse_inv] >>
  `retpc_shape_ok clean /\ reachable_fn clean = clean` by
    (fs[scfg_reachuses_inv_def] >>
     mp_tac (Q.INST [`f` |-> `f`] retpc_initial_shape) >>
     mp_tac (Q.INST [`f` |-> `f`] retpc_initial_reachable_identity) >>
     simp[GSYM (Abbr `clean`)]) >>
  `all_reachable clean` by
    (fs[scfg_reachuses_inv_def] >> simp[Abbr `clean`, all_reachable_def,
       remove_unreachable_blocks_reachable, fn_reachable_iff_reachable]) >>
  Cases_on `collapse_dfs clean [] [] entry` >> PairCases_on `r` >>
  rename1 `collapse_dfs clean [] [] entry = (merged,labels,visited)` >>
  `wf_function clean` by fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
  `scfg_collapse_inv merged` by
    (mp_tac (Q.SPECL [`clean`,`[]`,`[]`,`entry`] (cj 1 collapse_reachuses_inv_joint)) >> simp[]) >>
  `all_reachable merged /\ fn_entry_label merged = fn_entry_label clean` by
    (mp_tac (Q.INST [`f` |-> `clean`, `lm` |-> `[]`, `vis` |-> `[]`, `lbl` |-> `entry`]
       collapse_dfs_pre_walk_entry_reachable) >> simp[]) >>
  `EVERY no_phis merged.fn_blocks` by
    metis_tac[collapse_dfs_no_phi, pairTheory.FST] >>
  `wf_function merged /\ fn_inst_wf merged` by fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
  `remove_unreachable_blocks merged = merged` by
    (irule retpc_remove_normalized_identity >> fs[wf_function_def]) >>
  `reachable_fn merged = merged` by simp[reachable_fn_no_phi_cleanup] >>
  `subst_block_labels_fn labels merged = merged` by
    (irule subst_block_labels_fn_inactive >> fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
     `ALL_DISTINCT (fn_labels clean)` by fs[wf_function_def] >>
     metis_tac[simplifyCfgStructTheory.collapse_dfs_sources_absent]) >>
  `^nonterminators merged = ^nonterminators clean` by
    (BETA_TAC >> mp_tac (Q.INST [`f` |-> `clean`, `lm` |-> `[]`, `vis` |-> `[]`, `lbl` |-> `entry`]
       collapse_dfs_data_insts) >> simp[]) >>
  `retpc_shape_ok merged` by
    (irule retpc_after_collapse >> simp[] >> qexists_tac `clean` >> fs[] >>
     mp_tac (BETA_RULE (Q.INST [`root` |-> `clean`, `f` |-> `clean`,
          `lm` |-> `[]`, `vis` |-> `[]`, `lbl` |-> `entry`] collapse_dfs_pre_walk_returns)) >>
     fs[retpc_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  simp[simplify_cfg_round_with_labels_def, GSYM (Abbr `clean`), fix_all_phis_no_phi_identity] >>
  RULE_ASSUM_TAC BETA_RULE >> simp[remove_unreachable_blocks_entry, SUBSET_DEF, MEM_FILTER] >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\i. MEM i (fn_insts f)`] remove_unreachable_blocks_every)) >>
  simp[EVERY_MEM] >>
  qpat_x_assum `set _ = set _` mp_tac >> simp[EXTENSION, MEM_FILTER] >> metis_tac[]
QED

Triviality simplify_cfg_iter_pre_walk_shape:
  !n f. scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks /\
    retpc_shape_ok f /\ EVERY o2_label_positions_ok (fn_insts f) ==>
    retpc_shape_ok (FST (simplify_cfg_iter_with_labels n f)) /\
    EVERY o2_label_positions_ok (fn_insts (FST (simplify_cfg_iter_with_labels n f))) /\
    fn_entry_label (FST (simplify_cfg_iter_with_labels n f)) = fn_entry_label f /\
    ^nonterminators (FST (simplify_cfg_iter_with_labels n f)) SUBSET ^nonterminators f
Proof
  BETA_TAC >> Induct >- simp[simplify_cfg_iter_with_labels_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  rename1 `simplify_cfg_round_with_labels f = (mid,lm)` >>
  `scfg_reachuses_inv mid /\ EVERY no_phis mid.fn_blocks` by
    metis_tac[simplify_cfg_round_reachuses_inv, simplify_cfg_round_no_phi, pairTheory.FST] >>
  `retpc_shape_ok mid /\ fn_entry_label mid = fn_entry_label f /\
    ^nonterminators mid SUBSET ^nonterminators f` by
    (BETA_TAC >> mp_tac (Q.INST [`f` |-> `f`] simplify_cfg_round_pre_walk_fields) >> simp[]) >>
  `EVERY o2_label_positions_ok (fn_insts mid)` by
    (fs[scfg_reachuses_inv_def] >>
     mp_tac (Q.INST [`f` |-> `f`] simplify_cfg_round_with_labels_o2_label_positions_ok) >> simp[]) >>
  simp[simplify_cfg_iter_with_labels_def] >> Cases_on `mid.fn_blocks = f.fn_blocks` >> simp[] >>
  qpat_x_assum `!g. scfg_reachuses_inv g /\ _ ==> _` (qspec_then `mid` mp_tac) >>
  Cases_on `simplify_cfg_iter_with_labels n mid` >> simp[] >> metis_tac[SUBSET_TRANS]
QED

Theorem simplify_cfg_pre_walk_shape:
  scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks /\
  retpc_shape_ok f /\ EVERY o2_label_positions_ok (fn_insts f) ==>
  retpc_shape_ok (simplify_cfg_fn f) /\
  EVERY o2_label_positions_ok (fn_insts (simplify_cfg_fn f))
Proof
  simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def] >>
  metis_tac[simplify_cfg_iter_pre_walk_shape]
QED

Theorem simplify_cfg_pre_walk_entry_nonterminators:
  scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks /\
  retpc_shape_ok f /\ EVERY o2_label_positions_ok (fn_insts f) ==>
  fn_entry_label (simplify_cfg_fn f) = fn_entry_label f /\
  ^nonterminators (simplify_cfg_fn f) SUBSET ^nonterminators f
Proof
  BETA_TAC >> simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def] >>
  metis_tac[simplify_cfg_iter_pre_walk_shape]
QED
