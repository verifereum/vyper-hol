Theory deadStoreElimRefProps
Ancestors
  deadStoreElimRefDefs passTransform passSharedDefs venomInst memLocDefs While

Theorem dse_ref_function_space_blocks_only:
  !space fn. dse_ref_function_space space fn with fn_blocks := fn.fn_blocks = fn
Proof
  rpt gen_tac >>
  simp[dse_ref_function_space_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `OWHILE continue_round advance_round start_state` >>
  Cases_on `OWHILE continue_round advance_round start_state`
  >- simp[clear_nops_function_def] >>
  rename1 `OWHILE continue_round advance_round start_state = SOME finished` >>
  qspecl_then [`continue_round`, `advance_round`, `start_state`] mp_tac
    (OWHILE_INV_IND |> INST_TYPE [alpha |-> ``:ir_function # mem_loc list # bool``]
      |> Q.INST [`P` |-> `\state. FST state with fn_blocks := fn.fn_blocks = fn`]) >>
  impl_tac >-
    (simp[Abbr `start_state`] >> rpt strip_tac >>
     rename1 `continue_round current` >> PairCases_on `current` >>
     simp[Abbr `advance_round`, dse_ref_round_def, LET_THM] >>
     rpt (pairarg_tac >> simp[function_map_transform_def]) >> fs[]) >>
  disch_then (drule_then assume_tac) >>
  PairCases_on `finished` >> gvs[clear_nops_function_def]
QED
