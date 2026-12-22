Theory icfAliasPositionsEmit
Ancestors
  icfAliasesEmit invokeCopyFwdCommonDefs sorting list While pair
(* This definition repeats icf_alias_use_positions for emission only. *)

Definition icf_alias_use_positions_list_def:
  icf_alias_use_positions_list (dfg : dfg_analysis) (aliases : string list) =
    FLAT (MAP (\v. MAP (\(inst, pos). (v, inst, pos))
                       (icf_use_positions dfg v)) aliases)
End

Triviality icf_aliases_step_list_distinct:
  ALL_DISTINCT aliases ==>
  ALL_DISTINCT (SND (icf_aliases_step_list dfg aliases))
Proof
  simp[icf_aliases_step_list_def, ALL_DISTINCT_APPEND, MEM_nub, MEM_FILTER]
QED

Triviality icf_collect_aliases_list_distinct:
  icf_collect_aliases_list md dfg root = SOME aliases ==>
  ALL_DISTINCT aliases
Proof
  simp[icf_collect_aliases_list_def, UNCURRY] >>
  qabbrev_tac `result = OWHILE (\(changed, _). changed)
    (\(_, aliases). icf_aliases_step_list dfg aliases) (T, [root])` >>
  Cases_on `result` >> simp[]
  >- (strip_tac >> gvs[]) >>
  rename1 `Abbrev (SOME state = _)` >> PairCases_on `state` >> rw[] >>
  qmatch_asmsub_abbrev_tac `OWHILE guard step _ = SOME _` >>
  mp_tac (OWHILE_INV_IND |> INST_TYPE [alpha |-> ``:bool # string list``]
    |> Q.INST [`P` |-> `\state. ALL_DISTINCT (SND state)`]) >>
  disch_then (qspecl_then [`guard`, `step`, `(T,[root])`] mp_tac) >>
  simp[Abbr `step`, FORALL_PROD, icf_aliases_step_list_distinct]
QED

Triviality icf_alias_use_positions_list_perm:
  PERM (icf_alias_use_positions dfg (set aliases))
       (icf_alias_use_positions_list dfg (nub aliases))
Proof
  simp[icf_alias_use_positions_def, icf_alias_use_positions_list_def] >>
  irule PERM_FLAT >> irule PERM_MAP >>
  `PERM (nub aliases) (SET_TO_LIST (set (nub aliases)))` by
    simp[GSYM ALL_DISTINCT_PERM_LIST_TO_SET_TO_LIST] >>
  metis_tac[PERM_SYM, nub_set]
QED

Theorem icf_collect_aliases_positions_list_perm:
  icf_collect_aliases_list md dfg root = SOME aliases ==>
  PERM (icf_alias_use_positions dfg (set aliases))
       (icf_alias_use_positions_list dfg aliases)
Proof
  strip_tac >> drule icf_collect_aliases_list_distinct >> strip_tac >>
  metis_tac[icf_alias_use_positions_list_perm, all_distinct_nub_id]
QED
