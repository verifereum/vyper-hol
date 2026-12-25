Theory fmpEntryRootPhase
Ancestors
  fmpLowerDefs fmpAnalysisDefs cfgDefs cfgHelpers irSupply venomInst relation
  fmpAlignment fmpRestoreErase venomLayout words arithmetic list rich_list finite_map

Triviality fmp_strip_bb_succ:
  MEM next (bb_succs bb) ==>
  MEM next (bb_succs (bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions))
Proof
  `!is. (case is of [] => [] | h::t =>
      REVERSE (nub (get_successors (LAST (h::t))))) =
    if is = [] then [] else REVERSE (nub (get_successors (LAST is)))` by
    (Cases >> simp[]) >>
  mp_tac (Q.ISPEC `bb.bb_instructions` SNOC_CASES) >>
  strip_tac >> asm_simp_tac (srw_ss()) [bb_succs_def, FILTER_SNOC] >>
  rename1 `bb.bb_instructions = SNOC last rest` >>
  Cases_on `last.inst_opcode = SETFMP` >>
  asm_simp_tac (srw_ss()) [get_successors_def, is_terminator_def]
QED

Triviality fmp_strip_succ_fold:
  !bbs raw stripped.
    (MEM next (fmap_lookup_list raw lbl) ==>
       MEM next (fmap_lookup_list stripped lbl)) ==>
    MEM next (fmap_lookup_list
      (FOLDL (\m bb. m |+ (bb.bb_label, bb_succs bb)) raw bbs) lbl) ==>
    MEM next (fmap_lookup_list
      (FOLDL (\m bb. m |+ (bb.bb_label, bb_succs bb)) stripped
        (MAP (\bb. bb with bb_instructions :=
          FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) bbs)) lbl)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum match_mp_tac >>
  simp[fmap_lookup_list_update] >>
  metis_tac[fmp_strip_bb_succ]
QED

Triviality fmp_init_succs_empty:
  !bbs m.
    MEM next (fmap_lookup_list
      (FOLDL (\m bb. m |+ (bb.bb_label, [])) m bbs) lbl) ==>
    MEM next (fmap_lookup_list m lbl)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum drule >>
  simp[fmap_lookup_list_update] >> IF_CASES_TAC >> simp[]
QED

Theorem fmp_strip_cfg_edge:
  MEM next (cfg_succs_of (cfg_analyze fn) lbl) ==>
  MEM next (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) lbl)
Proof
  qspecl_then [`fn.fn_blocks`, `init_succs fn.fn_blocks`,
    `init_succs ((strip_dalloca_restores fn).fn_blocks)`] mp_tac
    (Q.INST [`next` |-> `next:string`, `lbl` |-> `lbl:string`]
      fmp_strip_succ_fold) >>
  `~MEM next (fmap_lookup_list (init_succs fn.fn_blocks) lbl)` by
    (simp[init_succs_def] >>
     metis_tac[fmp_init_succs_empty, fmap_lookup_list_fempty, MEM]) >>
  simp[cfg_analyze_succs, build_succs_def, strip_dalloca_restores_def]
QED

Theorem fmp_strip_cfg_path:
  RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) lbl next ==>
  RTC (\a b. MEM b (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) a)) lbl next
Proof
  strip_tac >> irule RTC_MONOTONE >>
  goal_assum (drule_at Any) >> simp[fmp_strip_cfg_edge]
QED

Definition fmp_entry_touch_blocks_def:
  fmp_entry_touch_blocks infos fn =
    FILTER (\bb.
      MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
      EXISTS (\inst.
        fmp_opcode_needs_fmp inst.inst_opcode \/
        case fmp_callee_info infos inst of
          SOME callee => callee.fi_needs_fmp
        | NONE => F) bb.bb_instructions) fn.fn_blocks
End

Definition fmp_entry_after_use_def:
  fmp_entry_after_use infos fn =
    FLAT (MAP (\lbl. SND (dfs_pre_walk (cfg_analyze fn).cfg_succs [] lbl))
      (FLAT (MAP (\bb. cfg_succs_of (cfg_analyze fn) bb.bb_label)
        (fmp_entry_touch_blocks infos fn))))
End

Triviality fmp_root_blocks_eq:
  fn.fn_blocks = entry::rest ==>
  fmp_entry_root_blocks infos fn =
    if MEM entry.bb_label (fmp_entry_after_use infos fn) then NONE
    else SOME (if FILTER (\lbl.
        ~MEM lbl (fmp_entry_after_use infos fn) /\
        (EXISTS (\bb. bb.bb_label = lbl) (fmp_entry_touch_blocks infos fn) \/
         EXISTS (\succ. MEM succ (fmp_entry_after_use infos fn))
           (cfg_succs_of (cfg_analyze fn) lbl)))
        (cfg_analyze fn).cfg_dfs_pre = [] then [entry.bb_label]
      else FILTER (\lbl.
        ~MEM lbl (fmp_entry_after_use infos fn) /\
        (EXISTS (\bb. bb.bb_label = lbl) (fmp_entry_touch_blocks infos fn) \/
         EXISTS (\succ. MEM succ (fmp_entry_after_use infos fn))
           (cfg_succs_of (cfg_analyze fn) lbl)))
        (cfg_analyze fn).cfg_dfs_pre)
Proof
  simp[fmp_entry_root_blocks_def, fmp_entry_after_use_def, fmp_entry_touch_blocks_def]
QED

Theorem fmp_entry_roots_same_touch:
  fmp_entry_touch_blocks infos fn = fmp_entry_touch_blocks infos2 fn ==>
  fmp_entry_root_blocks infos fn = fmp_entry_root_blocks infos2 fn
Proof
  Cases_on `fn.fn_blocks` >- simp[fmp_entry_root_blocks_def] >>
  strip_tac >> drule fmp_root_blocks_eq >>
  disch_then (fn th => PURE_REWRITE_TAC[th]) >>
  simp[fmp_entry_after_use_def]
QED

Theorem fmp_entry_after_use_reach:
  MEM lbl (fmp_entry_after_use infos fn) <=>
  ?bb succ.
    MEM bb (fmp_entry_touch_blocks infos fn) /\
    MEM succ (cfg_succs_of (cfg_analyze fn) bb.bb_label) /\
    RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) succ lbl
Proof
  simp[fmp_entry_after_use_def, MEM_FLAT, MEM_MAP, cfg_succs_of_def] >>
  metis_tac[dfs_pre_walk_sound_thm, dfs_pre_walk_complete]
QED

Theorem fmp_entry_roots_nonempty:
  fmp_entry_root_blocks infos fn = SOME roots ==> roots <> []
Proof
  Cases_on `fn.fn_blocks` >- simp[fmp_entry_root_blocks_def] >>
  drule fmp_root_blocks_eq >> disch_then (fn th => PURE_REWRITE_TAC[th]) >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  strip_tac >> gvs[]
QED

Theorem fmp_entry_after_use_closed:
  MEM lbl (fmp_entry_after_use infos fn) /\
  RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) lbl next ==>
  MEM next (fmp_entry_after_use infos fn)
Proof
  simp[fmp_entry_after_use_reach] >> metis_tac[RTC_TRANS]
QED

Theorem fmp_entry_touch_locks:
  MEM bb (fmp_entry_touch_blocks infos fn) /\
  MEM succ (cfg_succs_of (cfg_analyze fn) bb.bb_label) ==>
  MEM succ (fmp_entry_after_use infos fn)
Proof
  simp[fmp_entry_after_use_reach] >> metis_tac[RTC_REFL]
QED

Theorem fmp_entry_roots_before_use:
  fmp_entry_root_blocks infos fn = SOME roots /\ MEM lbl roots ==>
  ~MEM lbl (fmp_entry_after_use infos fn)
Proof
  Cases_on `fn.fn_blocks` >- simp[fmp_entry_root_blocks_def] >>
  drule fmp_root_blocks_eq >> disch_then (fn th => PURE_REWRITE_TAC[th]) >>
  rw[MEM_FILTER] >> gvs[MEM_FILTER]
QED

Theorem fmp_entry_root_at_lock:
  fmp_entry_root_blocks infos fn = SOME roots /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  ~MEM lbl (fmp_entry_after_use infos fn) /\
  (EXISTS (\bb. bb.bb_label = lbl) (fmp_entry_touch_blocks infos fn) \/
   ?succ. MEM succ (cfg_succs_of (cfg_analyze fn) lbl) /\
          MEM succ (fmp_entry_after_use infos fn)) ==>
  MEM lbl roots
Proof
  Cases_on `fn.fn_blocks` >- simp[fmp_entry_root_blocks_def] >>
  drule fmp_root_blocks_eq >> disch_then (fn th => PURE_REWRITE_TAC[th]) >>
  rw[EXISTS_MEM] >> gvs[MEM_FILTER, FILTER_EQ_NIL, EVERY_MEM] >>
  metis_tac[]
QED

Triviality fmp_entry_bound_fold_upper:
  !xs acc. EVERY (\x. x <= eom) xs /\ acc <= eom ==>
    FOLDL MAX acc xs <= eom
Proof
  Induct >> simp[MAX_LE] >> metis_tac[]
QED

Theorem fmp_make_entry_roots_bound:
  fmp_make_entry_roots cfg ends runner supply labels = SOME (roots,out) /\
  FLOOKUP roots root = SOME inst ==>
  ?bound.
    inst.inst_opcode = INITIAL_FMP /\
    inst.inst_operands = [Lit (n2w bound)] /\
    inst.inst_outputs = [runner] /\
    (EVERY (\lbl. !b. FLOOKUP ends lbl = SOME b ==> b <= eom)
      (SND (dfs_pre_walk cfg.cfg_succs [] root)) ==> bound <= eom) /\
    (!lbl. RTC (\a c. MEM c (cfg_succs_of cfg a)) root lbl ==>
      ?b. FLOOKUP ends lbl = SOME b /\ b <= bound)
Proof
  MAP_EVERY qid_spec_tac [`roots`, `out`, `supply`] >>
  Induct_on `labels`
  >- simp[fmp_make_entry_roots_def, FLOOKUP_EMPTY]
  >> simp[fmp_make_entry_roots_def, combinTheory.o_DEF] >> rpt gen_tac >>
  Cases_on `fresh_inst_id supply` >> simp[] >>
  qmatch_goalsub_rename_tac `fmp_make_entry_roots cfg ends runner supply1 labels` >>
  Cases_on `fmp_make_entry_roots cfg ends runner supply1 labels` >> simp[] >>
  PairCases_on `x` >> simp[] >> strip_tac >> gvs[FLOOKUP_UPDATE] >>
  Cases_on `root = h` >> gvs[]
  >- (qexists_tac `FOLDL MAX 0
        (MAP (\l. THE (FLOOKUP ends l)) (SND (dfs_pre_walk cfg.cfg_succs [] h)))` >>
      rpt conj_tac
      >- simp[mk_inst_def]
      >- simp[mk_inst_def, FOLDL_MAP]
      >- simp[mk_inst_def]
      >- (strip_tac >> irule fmp_entry_bound_fold_upper >> simp[EVERY_MAP, EVERY_MEM] >>
          rpt strip_tac >> rename1 `THE (FLOOKUP ends lbl) <= eom` >>
          `FLOOKUP ends lbl <> NONE` by fs[EVERY_MEM] >>
          Cases_on `FLOOKUP ends lbl` >> gvs[EVERY_MEM] >> metis_tac[]) >>
      rpt strip_tac >>
      `MEM lbl (SND (dfs_pre_walk cfg.cfg_succs [] h))` by
        (irule dfs_pre_walk_complete >> fs[cfg_succs_of_def]) >>
      `FLOOKUP ends lbl <> NONE` by fs[EVERY_MEM] >>
      Cases_on `FLOOKUP ends lbl` >> gvs[] >>
      irule foldl_max_bound >> simp[MEM_MAP] >>
      disj2_tac >> qexists_tac `lbl` >> simp[]) >>
  metis_tac[]
QED

Theorem fmp_make_entry_roots_metadata:
  !labels supply roots out.
    fmp_make_entry_roots cfg ends runner supply labels = SOME (roots,out) /\
    FLOOKUP roots lbl = SOME inst ==>
    inst.inst_error_msg = NONE /\ inst.inst_alloc_pin = NONE
Proof
  Induct >> simp[fmp_make_entry_roots_def, FLOOKUP_EMPTY, combinTheory.o_DEF] >>
  rpt gen_tac >> Cases_on `fresh_inst_id supply` >> simp[] >>
  qmatch_goalsub_rename_tac `fmp_make_entry_roots cfg ends runner supply1 labels` >>
  Cases_on `fmp_make_entry_roots cfg ends runner supply1 labels` >> simp[] >>
  PairCases_on `x` >> simp[] >> strip_tac >>
  Cases_on `lbl = h` >> gvs[FLOOKUP_UPDATE, mk_inst_def] >> metis_tac[]
QED

Theorem fmp_entry_roots_domain:
  !labels supply roots out.
    fmp_make_entry_roots cfg ends runner supply labels = SOME (roots,out) ==>
    (IS_SOME (FLOOKUP roots lbl) <=> MEM lbl labels)
Proof
  Induct >> simp[fmp_make_entry_roots_def, FLOOKUP_EMPTY, combinTheory.o_DEF] >>
  rpt gen_tac >> Cases_on `fresh_inst_id supply` >> simp[] >>
  qmatch_goalsub_rename_tac `fmp_make_entry_roots cfg ends runner supply1 labels` >>
  Cases_on `fmp_make_entry_roots cfg ends runner supply1 labels` >> simp[] >>
  PairCases_on `x` >> simp[] >> strip_tac >>
  Cases_on `lbl = h` >> gvs[FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem fmp_install_entry_root_lookup:
  lookup_block lbl blocks = SOME bb /\ FLOOKUP roots lbl = SOME inst ==>
  ?n. lookup_block lbl (fmp_install_entry_roots entry roots blocks) =
      SOME (bb with bb_instructions :=
        TAKE n bb.bb_instructions ++ [inst] ++ DROP n bb.bb_instructions) /\
      n = (if lbl = entry then
             LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
           else phi_prefix_length bb.bb_instructions)
Proof
  simp[fmp_install_entry_roots_def] >>
  MAP_EVERY qid_spec_tac [`bb`, `blocks`] >>
  Induct >> simp[lookup_block_def, FIND_thm] >>
  gen_tac >> Cases_on `FLOOKUP roots h.bb_label` >>
  Cases_on `h.bb_label = lbl` >> simp[] >>
  rpt strip_tac >> gvs[] >>
  first_x_assum (qspec_then `bb` mp_tac) >> simp[lookup_block_def]
QED

Theorem fmp_entry_seed_bounds:
  bound <= eom /\ initial_fmp_value spill eom <= w2n (raw : bytes32) ==>
  spill <= initial_fmp_value spill bound /\
  bound <= initial_fmp_value spill bound /\
  initial_fmp_value spill bound <= w2n raw /\
  w2n (n2w bound : bytes32) = bound
Proof
  rpt strip_tac
  >- (simp[initial_fmp_value_def] >> mp_tac (Q.INST [`n` |-> `MAX bound spill`] ceil32_ge) >>
      simp[MAX_DEF])
  >- (simp[initial_fmp_value_def] >> mp_tac (Q.INST [`n` |-> `MAX bound spill`] ceil32_ge) >>
      simp[MAX_DEF])
  >- (`ceil32 (MAX bound spill) <= ceil32 (MAX eom spill)` suffices_by
        fs[initial_fmp_value_def] >>
      simp[ceil32_div_mul] >> irule DIV_LE_MONOTONE >>
      simp[MAX_LE] >> fs[MAX_DEF])
  >> `eom <= initial_fmp_value spill eom` by
       (simp[initial_fmp_value_def] >> mp_tac (Q.INST [`n` |-> `MAX eom spill`] ceil32_ge) >>
        simp[MAX_DEF]) >>
  `w2n raw < dimword (:256)` by simp[w2n_lt] >>
  simp[w2n_n2w, LESS_MOD]
QED

Datatype:
  fmp_entry_phase = FmpBeforeUse | FmpPendingRoot | FmpAfterUse
End

Definition fmp_entry_phase_def:
  fmp_entry_phase infos fn lbl root_ran =
    if MEM lbl (fmp_entry_after_use infos fn) \/
       (root_ran /\ EXISTS (\bb. bb.bb_label = lbl)
          (fmp_entry_touch_blocks infos fn))
    then FmpAfterUse
    else if root_ran then FmpPendingRoot else FmpBeforeUse
End

Theorem fmp_entry_phase_edge:
  fmp_entry_root_blocks infos fn = SOME roots /\
  MEM from_lbl (cfg_analyze fn).cfg_dfs_pre /\
  MEM to_lbl (cfg_succs_of (cfg_analyze fn) from_lbl) ==>
  (case fmp_entry_phase infos fn from_lbl (MEM from_lbl roots) of
     FmpBeforeUse => ~MEM to_lbl (fmp_entry_after_use infos fn)
   | FmpPendingRoot => T
   | FmpAfterUse => MEM to_lbl (fmp_entry_after_use infos fn)) /\
  (MEM to_lbl (fmp_entry_after_use infos fn) ==> ~MEM to_lbl roots)
Proof
  strip_tac >> conj_tac
  >- (simp[fmp_entry_phase_def] >> IF_CASES_TAC
      >- (fs[EXISTS_MEM]
          >- (irule fmp_entry_after_use_closed >> qexists_tac `from_lbl` >>
              simp[] >> irule RTC_SINGLE >> simp[])
          >> gvs[] >> drule_all fmp_entry_touch_locks >> simp[]) >>
      IF_CASES_TAC >> simp[] >> metis_tac[fmp_entry_root_at_lock]) >>
  metis_tac[fmp_entry_roots_before_use]
QED

Theorem fmp_entry_floor_covers_successor:
  fmp_make_entry_roots cfg ends runner supply labels = SOME (roots,out) /\
  FLOOKUP roots root = SOME inst /\ inst.inst_operands = [Lit bound] /\
  RTC (\a b. MEM b (cfg_succs_of cfg a)) root from_lbl /\
  MEM to_lbl (cfg_succs_of cfg from_lbl) /\
  (!lbl n. FLOOKUP ends lbl = SOME n ==> n <= eom) /\
  initial_fmp_value spill eom <= w2n (raw : bytes32) ==>
  RTC (\a b. MEM b (cfg_succs_of cfg a)) root to_lbl /\
  ?end_bound. FLOOKUP ends to_lbl = SOME end_bound /\
    end_bound <= initial_fmp_value spill (w2n bound) /\
    initial_fmp_value spill (w2n bound) <= w2n raw
Proof
  strip_tac >>
  `RTC (\a b. MEM b (cfg_succs_of cfg a)) from_lbl to_lbl` by
    (irule RTC_SINGLE >> simp[]) >>
  `RTC (\a b. MEM b (cfg_succs_of cfg a)) root to_lbl` by
    (irule RTC_TRANS >> qexists_tac `from_lbl` >> simp[]) >>
  drule_all fmp_make_entry_roots_bound >>
  disch_then (qspec_then `eom` (qx_choose_then `seed_bound` strip_assume_tac)) >>
  `seed_bound <= eom` by (fs[EVERY_MEM] >> metis_tac[]) >>
  drule_all fmp_entry_seed_bounds >> strip_tac >>
  qpat_x_assum `!lbl. RTC _ _ lbl ==> _` (drule_then strip_assume_tac) >>
  gvs[] >> qexists_tac `b` >> simp[] >> decide_tac
QED
