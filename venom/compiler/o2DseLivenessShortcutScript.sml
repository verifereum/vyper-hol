Theory o2DseLivenessShortcut
Ancestors
  deadStoreElimRefDefs o2DseLivenessIndex deadStoreElimDefs
  cfgDefs cfgHelpers basePtrDefs memLocDefs memLocProps memAliasDefs venomInst
  list rich_list finite_map relation pred_set pair option

Theorem dse_ref_reachable_after_rtc:
  !cfg start start_index succ target target_index.
    MEM succ (cfg_succs_of cfg start) /\
    RTC (\a b. MEM b (cfg_succs_of cfg a)) succ target ==>
    dse_ref_reachable_after cfg start start_index target target_index
Proof
  simp[dse_ref_reachable_after_def, cfg_succs_of_def, EXISTS_MEM] >>
  metis_tac[dfs_pre_walk_complete]
QED

Triviality reads_only_false:
  !occurrences dfg bp cfg space removed alias_set start start_index query_id found.
    dse_ref_reads_only dfg bp cfg space removed alias_set start start_index query_id
      found occurrences = SOME F ==>
    ~found /\ !lbl idx inst.
      MEM (lbl, idx, inst) occurrences /\ inst.inst_id <> query_id ==>
      ~dse_ref_reachable_after cfg start start_index lbl idx
Proof
  Induct >> simp[dse_ref_reads_only_def] >>
  gen_tac >> PairCases_on `h` >> simp[dse_ref_reads_only_def] >>
  rpt gen_tac >> rpt COND_CASES_TAC >> simp[] >>
  strip_tac >> first_x_assum (drule_then strip_assume_tac) >> gvs[] >> metis_tac[]
QED

Triviality index_point_in_domain:
  !index loc point.
    MEM point (fmap_lookup_list index loc) ==> loc IN FDOM index
Proof
  rpt gen_tac >> CCONTR_TAC >> gvs[fmap_lookup_list_not_in_fdom]
QED

Triviality point_in_slice:
  !locations loc index point.
    MEM loc locations /\ MEM point (fmap_lookup_list index loc) ==>
    MEM point (nub (FLAT (MAP (fmap_lookup_list index) locations)))
Proof
  simp[MEM_nub, MEM_FLAT, MEM_MAP] >> metis_tac[]
QED

Triviality two_occurrences:
  !xs x y. MEM x xs /\ MEM y xs /\ x <> y ==> LENGTH xs <> 1
Proof
  Cases >> simp[] >> gen_tac >> gen_tac >> Cases_on `t` >> simp[]
QED

Theorem dse_ref_shortcuts_preserve_reads:
  !current_dfg removed dfg bp cfg space fn bb idx read_bb j loc aliases index.
    MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
    MEM read_bb fn.fn_blocks /\ j < LENGTH read_bb.bb_instructions /\
    (EL j read_bb.bb_instructions).inst_id <> (EL idx bb.bb_instructions).inst_id /\
    dse_ref_reachable_after cfg bb.bb_label idx read_bb.bb_label j /\
    dse_inst_reads_alias dfg FEMPTY bp space loc (EL j read_bb.bb_instructions) /\
    (aliases, index) = dse_ref_access_index dfg bp space fn /\
    loc = bp_get_write_location dfg bp (EL idx bb.bb_instructions) space ==>
    loc.ml_size <> SOME 0 /\ loc IN FDOM aliases /\
    LENGTH (nub (FLAT (MAP (fmap_lookup_list index)
      (nub (loc :: fmap_lookup_list aliases loc))))) <> 1 /\
    dse_ref_reads_only current_dfg bp cfg space removed
      (nub (loc :: fmap_lookup_list aliases loc)) bb.bb_label idx
      (EL idx bb.bb_instructions).inst_id F
      (nub (FLAT (MAP (fmap_lookup_list index)
        (nub (loc :: fmap_lookup_list aliases loc))))) <> SOME F
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `store_inst = EL idx bb.bb_instructions` >>
  qabbrev_tac `read_inst = EL j read_bb.bb_instructions` >>
  qabbrev_tac `read_loc = bp_get_read_location dfg bp read_inst space` >>
  `may_overlap read_loc loc` by
    fs[dse_inst_reads_alias_def, markerTheory.Abbrev_def, ma_may_alias_def, FLOOKUP_DEF] >>
  `read_loc.ml_size <> SOME 0 /\ loc.ml_size <> SOME 0` by
    fs[Once may_overlap_def] >>
  `wf_alias_sets aliases /\ FDOM aliases = FDOM index` by
    (mp_tac (Q.SPECL [`dfg`, `bp`, `space`, `fn`] dse_ref_access_index_wf) >>
     qpat_x_assum `(aliases, index) = _` (fn th => simp[GSYM th])) >>
  `MEM (bb.bb_label, idx, store_inst) (fmap_lookup_list index loc)` by
    (qpat_x_assum `(aliases, index) = _` (SUBST1_TAC o SIMP_RULE (srw_ss()) [] o
        AP_TERM ``SND:dse_index_state -> (mem_loc, (string # num # instruction) list) fmap``) >>
     simp[dse_ref_access_index_mem, Abbr `store_inst`] >>
     qexists_tac `bb` >> fs[]) >>
  `MEM (read_bb.bb_label, j, read_inst) (fmap_lookup_list index read_loc)` by
    (qpat_x_assum `(aliases, index) = _` (SUBST1_TAC o SIMP_RULE (srw_ss()) [] o
        AP_TERM ``SND:dse_index_state -> (mem_loc, (string # num # instruction) list) fmap``) >>
     simp[dse_ref_access_index_mem, Abbr `read_inst`, Abbr `read_loc`] >>
     qexists_tac `read_bb` >> fs[markerTheory.Abbrev_def]) >>
  `loc IN FDOM aliases /\ read_loc IN FDOM aliases` by metis_tac[index_point_in_domain] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qabbrev_tac `locations = nub (loc :: fmap_lookup_list aliases loc)` >>
  `MEM loc locations` by simp[Abbr `locations`, MEM_nub] >>
  `MEM read_loc locations` by
    (Q.UNABBREV_TAC `locations` >> irule dse_ref_alias_set_mem >>
     metis_tac[may_overlap_sym]) >>
  qabbrev_tac `occurrences = nub (FLAT (MAP (fmap_lookup_list index) locations))` >>
  `MEM (bb.bb_label, idx, store_inst) occurrences /\
   MEM (read_bb.bb_label, j, read_inst) occurrences` by
    (Q.UNABBREV_TAC `occurrences` >> metis_tac[point_in_slice]) >>
  conj_tac
  >- (irule two_occurrences >>
      qexistsl_tac [`(bb.bb_label, idx, store_inst)`, `(read_bb.bb_label, j, read_inst)`] >>
      fs[] >> metis_tac[]) >>
  disch_then (strip_assume_tac o MATCH_MP reads_only_false) >>
  metis_tac[]
QED
