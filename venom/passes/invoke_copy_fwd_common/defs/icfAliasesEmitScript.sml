Theory icfAliasesEmit
Ancestors
  invokeCopyFwdCommonDefs readonlyMemoryArgsDefs dfgDefs
  venomInst arithmetic finite_map pair pred_set While list
(* These definitions repeat icf_aliases_step and icf_collect_aliases for emission only. *)

Definition icf_aliases_step_list_def:
  icf_aliases_step_list (dfg : dfg_analysis) (aliases : string list) =
    let candidates = FLAT (MAP (\v.
      FLAT (MAP (\inst.
        if inst.inst_opcode = ASSIGN then
          case inst.inst_outputs of
            [out] => [out]
          | _ => []
        else []) (dfg_get_uses dfg v))) aliases) in
    let added = nub (FILTER (\v. ~MEM v aliases) candidates) in
    (added <> [], aliases ++ added)
End

Definition icf_collect_aliases_list_def:
  icf_collect_aliases_list (md : string set) (dfg : dfg_analysis) root =
    let result = OWHILE (\(changed, _). changed)
      (\(_, aliases). icf_aliases_step_list dfg aliases) (T, [root]) in
    let aliases = case result of
                    NONE => [root]
                  | SOME (_, aliases) => aliases in
    if EVERY (\v. v = root \/ v NOTIN md) aliases then SOME aliases else NONE
End

Theorem icf_aliases_step_list_equation:
  !dfg aliases.
    icf_aliases_step dfg (set aliases) =
    (FST (icf_aliases_step_list dfg aliases),
     set (SND (icf_aliases_step_list dfg aliases)))
Proof
  rpt gen_tac >>
  `!inst out.
     MEM out (if inst.inst_opcode = ASSIGN then
                case inst.inst_outputs of [v] => [v] | _ => []
              else []) <=>
     inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [out]` by
    (rpt gen_tac >> Cases_on `inst.inst_opcode = ASSIGN` >> simp[] >>
     Cases_on `inst.inst_outputs` >> simp[] >>
     rename1 `inst.inst_outputs = _::rest` >> Cases_on `rest` >>
     simp[EQ_SYM_EQ]) >>
  `SND (icf_aliases_step dfg (set aliases)) =
     set (SND (icf_aliases_step_list dfg aliases))` by
    (simp[EXTENSION, icf_aliases_step_mem, icf_aliases_step_list_def,
          MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
     metis_tac[]) >>
  PURE_ONCE_REWRITE_TAC[PAIR_FST_SND_EQ] >> simp[icf_aliases_step_changed] >>
  simp[icf_aliases_step_list_def, EXTENSION, FILTER_EQ_NIL, MEM_FILTER,
       EVERY_MEM] >> metis_tac[]
QED

Triviality icf_aliases_owhile_list:
  OWHILE (\(changed, _). changed)
    (\(_, aliases). icf_aliases_step dfg aliases) (T, {root}) =
  OPTION_MAP (\(changed, aliases). (changed, set aliases))
    (OWHILE (\(changed, _). changed)
       (\(_, aliases). icf_aliases_step_list dfg aliases) (T, [root]))
Proof
  qabbrev_tac `set_step = \(_:bool, aliases). icf_aliases_step dfg aliases` >>
  qabbrev_tac `list_step = \(_:bool, aliases). icf_aliases_step_list dfg aliases` >>
  `!n. FUNPOW set_step n (T, {root}) =
     (FST (FUNPOW list_step n (T, [root])),
      set (SND (FUNPOW list_step n (T, [root]))))` by
    (Induct >> simp[FUNPOW_SUC] >>
     Cases_on `FUNPOW list_step n (T, [root])` >>
     simp[Abbr `set_step`, Abbr `list_step`, icf_aliases_step_list_equation]) >>
  simp[OWHILE_def, UNCURRY] >> rw[UNCURRY]
QED

Theorem icf_collect_aliases_list_equation:
  !md dfg root.
    icf_collect_aliases md dfg root =
    OPTION_MAP set (icf_collect_aliases_list md dfg root)
Proof
  rpt gen_tac >>
  `!aliases. DISJOINT (set aliases DELETE root) md <=>
    EVERY (\v. v = root \/ v NOTIN md) aliases` by
    (simp[DISJOINT_ALT, EVERY_MEM] >> metis_tac[]) >>
  simp[icf_collect_aliases_def, icf_collect_aliases_list_def,
       icf_aliases_owhile_list, UNCURRY] >>
  qabbrev_tac `result = OWHILE (\(changed, _). changed)
    (\(_, aliases). icf_aliases_step_list dfg aliases) (T, [root])` >>
  Cases_on `result` >> simp[] >>
  rename1 `Abbrev (SOME state = _)` >> PairCases_on `state` >> rw[]
QED

Theorem icf_multi_defined_vars_equation:
  !func.
    icf_multi_defined_vars func =
    (\v. case FLOOKUP (fn_var_defs func) v of
           NONE => F
         | SOME insts => 1 < LENGTH insts)
Proof
  simp[icf_multi_defined_vars_def, EXTENSION, SPECIFICATION] >>
  rpt gen_tac >> rename1 `FLOOKUP (fn_var_defs func) var` >>
  Cases_on `FLOOKUP (fn_var_defs func) var` >> simp[]
QED
