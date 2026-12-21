Theory o2DseLivenessIndex
Ancestors
  deadStoreElimRefDefs memAliasProofs cfgHelpers makeSsaCurrentProps
  finite_map pred_set list rich_list memAliasDefs cfgDefs basePtrDefs venomInst

val _ = type_abbrev ("dse_index_state",
  ``:alias_sets # (mem_loc, (string # num # instruction) list) fmap``);

val index_wf = ``\(aliases:alias_sets, index:(mem_loc, (string # num # instruction) list) fmap).
  wf_alias_sets aliases /\ FDOM aliases = FDOM index``;

Triviality index_location_wf:
  !state occurrence loc.
    ^index_wf state ==> ^index_wf (dse_ref_index_location occurrence loc state)
Proof
  Cases >> rw[dse_ref_index_location_def, ma_add_location_fdom, FDOM_FUPDATE] >>
  metis_tac[ma_add_location_preserves_wf]
QED

Theorem dse_ref_access_index_wf:
  !dfg bp space fn. ^index_wf (dse_ref_access_index dfg bp space fn)
Proof
  rpt gen_tac >> simp[dse_ref_access_index_def] >>
  ho_match_mp_tac FOLDL_preserves >>
  conj_tac
  >- (rpt strip_tac >> ho_match_mp_tac FOLDL_preserves >>
      simp[] >> metis_tac[index_location_wf]) >>
  simp[wf_alias_sets_def, FLOOKUP_DEF]
QED

Theorem dse_ref_alias_query:
  !aliases read_loc query_loc.
    wf_alias_sets aliases ==>
    (ma_may_alias aliases read_loc query_loc <=>
     ma_may_alias FEMPTY read_loc query_loc)
Proof
  rw[ma_may_alias_iff] >> simp[ma_may_alias_def, FLOOKUP_DEF]
QED

Theorem dse_ref_alias_set_mem:
  !aliases load_loc query_loc.
    wf_alias_sets aliases /\ query_loc IN FDOM aliases /\
    load_loc IN FDOM aliases /\ may_overlap query_loc load_loc ==>
    MEM load_loc (nub (query_loc :: fmap_lookup_list aliases query_loc))
Proof
  rw[wf_alias_sets_def, fmap_lookup_list_def] >>
  Cases_on `FLOOKUP aliases query_loc` >> gvs[FLOOKUP_DEF] >>
  metis_tac[]
QED

Triviality index_location_mem:
  !point loc p other state.
    MEM p (fmap_lookup_list (SND (dse_ref_index_location point loc state)) other) <=>
    MEM p (fmap_lookup_list (SND state) other) \/
    (loc.ml_size <> SOME 0 /\ point = p /\ loc = other)
Proof
  rpt gen_tac >> Cases_on `state` >>
  rw[dse_ref_index_location_def, fmap_lookup_list_update] >>
  Cases_on `other = loc` >> gvs[] >> metis_tac[]
QED

Triviality fold_index_mem:
  !xs step has_point inserts state.
    (!st x. has_point (step st x) <=> has_point st \/ inserts x) ==>
    (has_point (FOLDL step state xs) <=> has_point state \/ EXISTS inserts xs)
Proof
  Induct >> simp[] >> metis_tac[]
QED

Triviality index_block_mem:
  !dfg bp space bb idxs point loc state.
    MEM point (fmap_lookup_list (SND (FOLDL (\st idx.
      dse_ref_index_location (bb.bb_label, idx, EL idx bb.bb_instructions)
        (bp_get_write_location dfg bp (EL idx bb.bb_instructions) space)
        (dse_ref_index_location (bb.bb_label, idx, EL idx bb.bb_instructions)
          (bp_get_read_location dfg bp (EL idx bb.bb_instructions) space) st))
      state idxs)) loc) <=>
    MEM point (fmap_lookup_list (SND state) loc) \/
    EXISTS (\idx. point = (bb.bb_label, idx, EL idx bb.bb_instructions) /\
      loc.ml_size <> SOME 0 /\
      (loc = bp_get_read_location dfg bp (EL idx bb.bb_instructions) space \/
       loc = bp_get_write_location dfg bp (EL idx bb.bb_instructions) space)) idxs
Proof
  ntac 4 gen_tac >> Induct >> simp[index_location_mem] >> metis_tac[]
QED

Theorem dse_ref_access_index_mem:
  !dfg bp space fn point loc.
    MEM point (fmap_lookup_list (SND (dse_ref_access_index dfg bp space fn)) loc) <=>
    ?bb idx. MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
      point = (bb.bb_label, idx, EL idx bb.bb_instructions) /\ loc.ml_size <> SOME 0 /\
      (loc = bp_get_read_location dfg bp (EL idx bb.bb_instructions) space \/
       loc = bp_get_write_location dfg bp (EL idx bb.bb_instructions) space)
Proof
  rpt gen_tac >> simp[dse_ref_access_index_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL index_block initial blocks` >>
  mp_tac (Q.ISPECL [`blocks:basic_block list`,
    `index_block:dse_index_state -> basic_block -> dse_index_state`,
    `\(st:dse_index_state). MEM point (fmap_lookup_list (SND st) (loc:mem_loc))`,
    `\bb. ?idx. idx < LENGTH bb.bb_instructions /\
      point = (bb.bb_label, idx, EL idx bb.bb_instructions) /\
      loc.ml_size <> SOME 0 /\
      (loc = bp_get_read_location dfg bp (EL idx bb.bb_instructions) space \/
       loc = bp_get_write_location dfg bp (EL idx bb.bb_instructions) space)`,
    `initial:dse_index_state`] fold_index_mem) >>
  impl_tac >- (simp[Abbr `index_block`, index_block_mem, EXISTS_MEM, MEM_COUNT_LIST]) >>
  simp[Abbr `initial`, Abbr `blocks`, fmap_lookup_list_fempty, EXISTS_MEM] >> metis_tac[]
QED
