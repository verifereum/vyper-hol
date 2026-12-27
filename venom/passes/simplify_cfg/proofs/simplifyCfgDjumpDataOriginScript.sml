Theory simplifyCfgDjumpDataOrigin
Ancestors
  o2DataLabelRefs
  simplifyCfgBypassDataflow simplifyCfgShape simplifyCfgDefs simplifyCfgInvariant
  simplifyCfgMapInvariant simplifyCfgReachuses simplifyCfgPhiProps simplifyCfgPhiRepair
  simplifyCfgStruct simplifyCfgLabelProps o1ContractSimplifyCfgSrcStatic
  simplifyCfgResolveDataMap o2ScfgDjumpLayout
  venomFnInstsProofs venomWf cfgTransform rich_list list pred_set

val listed_targets_in = ``\repr allowed inst. inst.inst_opcode = DJMP ==>
  !lbl. MEM (Label lbl) (DROP 1 inst.inst_operands) ==> repr lbl IN allowed``

Triviality listed_targets_subst:
  ^listed_targets_in repr allowed inst /\ repr old = repr new ==>
  ^listed_targets_in repr allowed (subst_label_inst old new inst)
Proof
  simp[subst_label_inst_def, GSYM MAP_DROP, MEM_MAP] >>
  rpt strip_tac >> rename1 `Label lbl = subst_label_op old new operand` >>
  Cases_on `operand` >> gvs[subst_label_op_def] >>
  fs[AllCaseEqs()] >> metis_tac[]
QED

Triviality listed_targets_canon:
  ^listed_targets_in repr allowed inst ==>
  ^listed_targets_in repr allowed (canon_jnz_inst inst)
Proof
  Cases_on `canon_jnz_inst inst = inst` >> simp[] >>
  drule_then strip_assume_tac canon_jnz_inst_changed >> simp[]
QED

Triviality listed_targets_phi_bypass:
  ^listed_targets_in repr allowed inst ==>
  ^listed_targets_in repr allowed (update_phi_bypass a b inst)
Proof
  Cases_on `inst.inst_opcode = PHI` >>
  simp[update_phi_bypass_def, update_phi_bypass_opcode] >> rw[]
QED

Theorem bypass_preserves_listed_target_representatives:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  EVERY (\(old,new). repr old = repr new) lm' /\
  EVERY (^listed_targets_in repr allowed) (fn_insts f) ==>
  EVERY (^listed_targets_in repr allowed) (fn_insts g)
Proof
  strip_tac >> rewrite_tac[EVERY_MEM] >> rpt strip_tac >>
  drule fn_insts_mem_block >> strip_tac >>
  drule_all do_merge_jump_block_map >> strip_tac >>
  rename1 `bb_succs b = [target]` >>
  `lm' = (b.bb_label,target)::lm` by fs[do_merge_jump_def, AllCaseEqs()] >>
  `repr b.bb_label = repr target` by fs[] >>
  fs[MEM_MAP] >>
  rename1 `MEM before_inst source.bb_instructions` >>
  `^listed_targets_in repr allowed before_inst` by
    (fs[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  qpat_x_assum `^listed_targets_in repr allowed before_inst` mp_tac >>
  qpat_x_assum `repr b.bb_label = repr target` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  rpt COND_CASES_TAC >> simp_tac bool_ss [combinTheory.I_THM] >>
  strip_tac >> strip_tac >>
  rpt (FIRST [match_mp_tac (BETA_RULE listed_targets_phi_bypass),
              match_mp_tac (BETA_RULE listed_targets_canon)]) >>
  FIRST [first_assum ACCEPT_TAC,
         match_mp_tac (BETA_RULE listed_targets_subst) >> asm_rewrite_tac []]
QED

val respects_events = ``\(repr : string -> 'a) events. EVERY (\(old,new). repr old = repr new) events``

Triviality collapse_preserves_listed_target_representatives:
  scfg_collapse_inv f /\ EVERY (^listed_targets_in repr allowed) (fn_insts f) /\
  collapse_dfs f [] [] entry = (g,events,visited) /\ ^respects_events repr events ==>
  EVERY (^listed_targets_in repr allowed) (fn_insts g)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`Q` |-> `\fn lm. scfg_collapse_inv fn /\
    (^respects_events repr lm ==> EVERY (^listed_targets_in repr allowed) (fn_insts fn))`]
      simplifyCfgMapInvariantTheory.collapse_dfs_preserves_map_predicate_joint)) >>
  impl_tac
  >- (conj_tac
      >- (map_every qx_gen_tac [`source`, `lm`, `a`, `b`, `target`, `lm'`] >>
          strip_tac >> conj_tac >- metis_tac[do_merge_jump_collapse_inv] >>
          strip_tac >>
          `wf_function source` by fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
          `ALL_DISTINCT (fn_labels source)` by fs[wf_function_def] >>
          drule_all do_merge_jump_event_labels >> strip_tac >>
          irule (BETA_RULE bypass_preserves_listed_target_representatives) >>
          qexistsl_tac [`a`, `b`, `source`, `lm`, `lm'`] >>
          fs[])
      >> rpt gen_tac >> strip_tac >> conj_tac
      >- metis_tac[chain_merge_collapse_inv, lookup_block_member_label] >>
      strip_tac >> irule (BETA_RULE (Q.INST [`P` |-> `^listed_targets_in repr allowed`]
                                chain_merge_every)) >>
      fs[subst_label_inst_def]) >>
  disch_then (mp_tac o Q.SPECL [`f`, `[]`, `[]`, `entry`] o cj 1) >> simp[]
QED

Triviality round_preserves_listed_target_representatives:
  scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks /\
  EVERY (^listed_targets_in repr allowed) (fn_insts f) /\
  simplify_cfg_round_with_labels f = (g,events) /\ ^respects_events repr events ==>
  EVERY (^listed_targets_in repr allowed) (fn_insts g)
Proof
  strip_tac >> Cases_on `fn_entry_label f` >> fs[simplify_cfg_round_with_labels_def] >>
  rename1 `fn_entry_label f = SOME entry` >>
  qabbrev_tac `clean = remove_unreachable_blocks f` >>
  `EVERY no_phis clean.fn_blocks` by simp[Abbr `clean`, remove_unreachable_blocks_no_phi] >>
  `fix_all_phis clean = clean` by simp[fix_all_phis_no_phi_identity] >>
  `scfg_collapse_inv clean` by metis_tac[repair_reachable_collapse_inv] >>
  `EVERY (^listed_targets_in repr allowed) (fn_insts clean)` by
    (simp[Abbr `clean`] >> irule remove_unreachable_blocks_every >> simp[]) >>
  Cases_on `collapse_dfs clean [] [] entry` >> PairCases_on `r` >>
  rename1 `collapse_dfs clean [] [] entry = (merged,log,visited)` >>
  gvs[EVERY_REVERSE] >>
  `EVERY (^listed_targets_in repr allowed) (fn_insts merged)` by
    (BETA_TAC >> irule (BETA_RULE collapse_preserves_listed_target_representatives) >>
     qexistsl_tac [`entry`, `log`, `clean`, `visited`] >> simp[]) >>
  `scfg_collapse_inv merged` by
    (mp_tac (Q.SPECL [`clean`, `[]`, `[]`, `entry`] (cj 1 collapse_reachuses_inv_joint)) >>
     simp[]) >>
  `EVERY no_phis merged.fn_blocks` by metis_tac[collapse_dfs_no_phi, pairTheory.FST] >>
  `subst_block_labels_fn log merged = merged` by
    (irule subst_block_labels_fn_inactive >>
     fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
     `ALL_DISTINCT (fn_labels clean)` by fs[wf_function_def] >>
     metis_tac[simplifyCfgStructTheory.collapse_dfs_sources_absent]) >>
  gvs[remove_unreachable_blocks_no_phi, fix_all_phis_no_phi_identity] >>
  irule remove_unreachable_blocks_every >> simp[]
QED

Triviality iter_preserves_listed_target_representatives:
  !n f g events. scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks /\
  EVERY (^listed_targets_in repr allowed) (fn_insts f) /\
  simplify_cfg_iter_with_labels n f = (g,events) /\ ^respects_events repr events ==>
  EVERY (^listed_targets_in repr allowed) (fn_insts g)
Proof
  Induct >- simp[simplify_cfg_iter_with_labels_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  rename1 `simplify_cfg_round_with_labels f = (mid,log)` >>
  fs[simplify_cfg_iter_with_labels_def] >>
  Cases_on `mid.fn_blocks = f.fn_blocks` >> gvs[] >>
  Cases_on `simplify_cfg_iter_with_labels n mid` >> gvs[EVERY_APPEND] >>
  `scfg_reachuses_inv mid /\ EVERY no_phis mid.fn_blocks` by
    metis_tac[simplify_cfg_round_reachuses_inv, simplify_cfg_round_no_phi, pairTheory.FST] >>
  `EVERY (^listed_targets_in repr allowed) (fn_insts mid)` by
    metis_tac[round_preserves_listed_target_representatives] >>
  first_x_assum irule >> metis_tac[]
QED

Theorem simplify_cfg_preserves_listed_target_representatives:
  scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks /\
  EVERY (^listed_targets_in repr allowed) (fn_insts f) /\
  simplify_cfg_fn_with_labels f = (g,events) /\ ^respects_events repr events ==>
  EVERY (^listed_targets_in repr allowed) (fn_insts g)
Proof
  simp[simplify_cfg_fn_with_labels_def] >> metis_tac[iter_preserves_listed_target_representatives]
QED

Theorem djmp_listed_operand_in_fn_labels:
  wf_function f /\ MEM inst (fn_insts f) /\ inst.inst_opcode = DJMP /\
  MEM (Label lbl) (DROP 1 inst.inst_operands) ==> MEM lbl (fn_labels f)
Proof
  Cases_on `inst.inst_operands` >>
  simp[] >> metis_tac[djmp_listed_at_block, djmp_listed_label_local]
QED

val string_targets_in = inst [alpha |-> Type `:string`] listed_targets_in

Theorem simplify_cfg_listed_target_from_data_relabel:
  scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks /\ wf_function g /\
  EVERY (^string_targets_in I targets) (fn_insts f) /\
  simplify_cfg_fn_with_labels f = (g,log) /\ resolve_label_map log = SOME resolved ==>
  EVERY (^string_targets_in I (IMAGE (relabel_label resolved) targets)) (fn_insts g)
Proof
  BETA_TAC >> strip_tac >>
  `ALL_DISTINCT (fn_labels f)` by fs[scfg_reachuses_inv_def, wf_function_def] >>
  `label_map_transition (fn_labels f) log (fn_labels g)` by
    (mp_tac (Q.INST [`func` |-> `f`] simplify_cfg_fn_with_labels_transition) >> simp[]) >>
  `chronological_label_map log` by fs[label_map_transition_def] >>
  `EVERY (\(a,b). relabel_label log a = relabel_label log b) log` by
    (simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[chronological_relabel_equates_endpoints]) >>
  `EVERY (^string_targets_in (relabel_label log)
    (IMAGE (relabel_label log) targets)) (fn_insts f)` by
    (BETA_TAC >> fs[EVERY_MEM, combinTheory.I_THM] >> metis_tac[IN_IMAGE]) >>
  `EVERY (^string_targets_in (relabel_label log)
    (IMAGE (relabel_label log) targets)) (fn_insts g)` by
    (mp_tac (BETA_RULE (Q.INST [`events` |-> `log`, `repr` |-> `relabel_label log`, `allowed` |->
       `IMAGE (relabel_label log) targets`]
       (INST_TYPE [alpha |-> Type `:string`] simplify_cfg_preserves_listed_target_representatives))) >>
     fs[]) >>
  simp[EVERY_MEM, combinTheory.I_THM, IN_IMAGE] >> rpt strip_tac >>
  drule_all djmp_listed_operand_in_fn_labels >> strip_tac >>
  `~MEM lbl (MAP FST log)` by (fs[label_map_transition_def, EVERY_MEM, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  `relabel_label log lbl = lbl` by metis_tac[o2DataLabelRefsTheory.relabel_label_avoids_sources] >>
  `relabel_label log lbl IN IMAGE (relabel_label log) targets` by (fs[EVERY_MEM] >> metis_tac[]) >>
  fs[IN_IMAGE] >> metis_tac[resolve_chronological_relabel]
QED
