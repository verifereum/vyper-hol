Theory midRu45Runs
Ancestors
  midRu45Blocks midRu45Steps midRu45Padding o2RunRemoveUnusedKeep
  o2RunKeepBoundary o2RunAssignElim venomFnInstsProofs
  o2Keep2Step o2RemoveUnusedKeepOrder o2RemoveUnusedKeepShape o1PassLift o1ContractSue
  gasEvents gasEventPadding gasCount
  venomInst venomState venomExecSemantics venomWf venomExecProofs venomExecProps
  contextCodegenRel contextCodegenRelProps stateEquiv stateFrame cfgTransformProps
  removeUnusedGasProofs removeUnusedProofs removeUnusedDefs removeUnusedCorrectnessProofs ctxLookupAgree
  list rich_list arithmetic

val kept = ``\i. MEM i (fn_insts fn')``;
val pre = ``wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn_entry_state fn root /\ MEM fn C.ctx_functions /\
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  ctx_agree R C D /\ fn_calls_within R fn /\ ~R fn.fn_name /\
  del = (\e. FST e = fn.fn_name /\ ~?j. MEM j (fn_insts fn') /\ j.inst_id = SND e)``;
val entry_ok = ``(!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
      ?sp. eval_phis s bb.bb_instructions = OK sp) /\
    (!i u. enters_block fn s u /\ active_inst fn i u ==> frame_reach C fn root i u)``;

Theorem ru45_run:
  !fuel s t.
    ^pre /\ ^entry_ok /\ ctx_labels_bound C s.vs_labels /\
    keep2_state_agrees fn fn' s t /\
    gas_event_pad del (gas_events_blocks fuel C fn s) s.vs_gas_readings t.vs_gas_readings ==>
    gas_events_blocks fuel D fn' t = FILTER (\e. ~del e) (gas_events_blocks fuel C fn s) /\
    keep2_result_rel fn fn' (run_blocks fuel C fn s) (run_blocks fuel D fn' t)
Proof
  Induct >- simp[run_blocks_def,gas_events_blocks_def,keep2_result_rel_def] >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o List.concat o map CONJUNCTS o CONJUNCTS) >>
  `s.vs_current_bb = t.vs_current_bb` by fs[keep2_state_lookup] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (`lookup_block t.vs_current_bb fn'.fn_blocks = NONE` by
        (fs[lookup_block_NONE,GSYM fn_labels_def] >> metis_tac[ru_function_labels]) >>
      ONCE_REWRITE_TAC [run_blocks_def,gas_events_blocks_def] >>
      asm_rewrite_tac[] >> simp[keep2_result_rel_def]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule_all ru_lookup_block_filter >> strip_tac >>
  rename1 `lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb'` >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
  `?sp. eval_phis s bb.bb_instructions = OK sp` by metis_tac[] >>
  `!i j. i < j /\ j < LENGTH bb.bb_instructions /\
      (EL j bb.bb_instructions).inst_opcode = PHI ==> (EL i bb.bb_instructions).inst_opcode = PHI` by
    metis_tac[remove_unused_wf_phi_prefix] >>
  `?tp. eval_phis t bb'.bb_instructions = OK tp /\ keep2_state_agrees fn fn' sp tp` by
    (qpat_assum `bb'.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th]) >>
     irule ru_phi_filter >>
     `EVERY (\i. MEM i (fn_insts fn)) bb.bb_instructions` by
       (simp[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
     `!i v. MEM i bb.bb_instructions /\ ~MEM i (fn_insts fn') /\ MEM v i.inst_outputs ==>
        ~MEM v (fn_ir_vars fn')` by metis_tac[MEM_fn_insts,ru_deleted_outputs] >>
     metis_tac[]) >>
  qabbrev_tac `u = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `v = tp with vs_inst_idx := phi_prefix_length bb'.bb_instructions` >>
  `DROP v.vs_inst_idx bb'.bb_instructions = FILTER ^kept (DROP u.vs_inst_idx bb.bb_instructions)` by
    (simp_tac (srw_ss()) [Abbr `u`,Abbr `v`] >>
     qpat_assum `bb'.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th]) >>
     irule ru_phi_suffix_filter >> metis_tac[]) >>
  `keep2_state_agrees fn fn' u v` by
    (simp_tac std_ss [Abbr `u`,Abbr `v`] >> metis_tac[ru_keep2_idx]) >>
  `u.vs_gas_readings = s.vs_gas_readings /\ v.vs_gas_readings = t.vs_gas_readings` by
    (simp_tac (srw_ss()) [Abbr `u`,Abbr `v`] >> metis_tac[gas_count_phis_ok]) >>
  `u.vs_current_bb = s.vs_current_bb /\ u.vs_inst_idx = phi_prefix_length bb.bb_instructions` by
    (simp[Abbr `u`] >> metis_tac[eval_phis_preserves_current_bb]) >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
  `ctx_labels_bound C u.vs_labels` by (simp[Abbr `u`] >> metis_tac[eval_phis_preserves_labels]) >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  `?i. get_instruction bb u.vs_inst_idx = SOME i` by
    simp[get_instruction_def,phi_prefix_length_lt_wf] >>
  `active_inst fn i u` by (irule lookup_instruction_active >> qexists_tac `bb` >> simp[]) >>
  `enters_block fn s u` by (simp[enters_block_def,Abbr `u`] >> metis_tac[]) >>
  `frame_reach C fn root i u` by metis_tac[] >>
  `run_blocks (SUC fuel) C fn s =
    case exec_block fuel C bb u of OK z =>
       if z.vs_halted then Halt z else run_blocks fuel C fn z
    | other => other` by
    (CONV_TAC (LHS_CONV (REWR_CONV run_blocks_def)) >> simp[Abbr `u`]) >>
  `run_blocks (SUC fuel) D fn' t =
    case exec_block fuel D bb' v of OK z =>
       if z.vs_halted then Halt z else run_blocks fuel D fn' z
    | other => other` by
    (CONV_TAC (LHS_CONV (REWR_CONV run_blocks_def)) >>
     qpat_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'`
       (fn th => PURE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss()) [] >>
     qpat_assum `eval_phis t bb'.bb_instructions = OK tp`
       (fn th => PURE_REWRITE_TAC [th]) >> simp_tac (srw_ss()) [Abbr `v`]) >>
  qabbrev_tac `rest = case exec_block fuel C bb u of OK z =>
    if z.vs_halted then [] else gas_events_blocks fuel C fn z
    | _ => []` >>
  `gas_events_blocks (SUC fuel) C fn s = gas_events_block fuel C fn.fn_name bb u ++ rest` by
    (CONV_TAC (LHS_CONV (REWR_CONV gas_events_blocks_def)) >> simp[Abbr `u`,Abbr `rest`]) >>
  `gas_event_pad del (gas_events_block fuel C fn.fn_name bb u ++ rest) u.vs_gas_readings v.vs_gas_readings` by metis_tac[] >>
  `gas_events_blocks (SUC fuel) D fn' t =
    gas_events_block fuel D fn'.fn_name bb' v ++
    (case exec_block fuel D bb' v of OK z =>
      if z.vs_halted then [] else gas_events_blocks fuel D fn' z | _ => [])` by
    (CONV_TAC (LHS_CONV (REWR_CONV gas_events_blocks_def)) >> simp[Abbr `v`]) >>
  `gas_events_block fuel D fn'.fn_name bb' v = FILTER (\e. ~del e) (gas_events_block fuel C fn.fn_name bb u) /\
   keep2_result_rel fn fn' (exec_block fuel C bb u) (exec_block fuel D bb' v) /\
   lift_result (\a b. gas_event_pad del rest a.vs_gas_readings b.vs_gas_readings)
               (\a b. gas_event_pad del rest a.vs_gas_readings b.vs_gas_readings)
               (\a b. gas_event_pad del rest a.vs_gas_readings b.vs_gas_readings)
     (exec_block fuel C bb u) (exec_block fuel D bb' v) /\
   (!z. exec_block fuel C bb u = OK z ==>
      ?j a. frame_reach C fn root j a /\ is_terminator j.inst_opcode /\ step_inst fuel C j a = OK z)` by
    (mp_tac (Q.SPECL [`u`,`v`,`i`,`rest`] ru45_block) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp_tac std_ss [BETA_THM]) >>
  qpat_x_assum `fn' = remove_unused_function_with _ _` (ASSUME_TAC o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  qpat_x_assum `del = _` (ASSUME_TAC o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  qpat_assum `run_blocks (SUC fuel) C fn s = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `run_blocks (SUC fuel) D fn' t = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `gas_events_blocks (SUC fuel) C fn s = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `gas_events_blocks (SUC fuel) D fn' t = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_x_assum `keep2_result_rel fn fn' (exec_block fuel C bb u) (exec_block fuel D bb' v)` mp_tac >>
  Cases_on `exec_block fuel C bb u` >> Cases_on `exec_block fuel D bb' v` >>
  simp_tac std_ss [keep2_result_rel_def] >> rpt disch_tac >>
  fs[keep2_result_rel_def,lift_result_def,Abbr `rest`,FILTER_APPEND] >>
  fs[] >>
  rename1 `exec_block fuel C bb u = OK us` >> rename1 `exec_block fuel D bb' v = OK vt` >>
  `us.vs_halted = vt.vs_halted` by fs[keep2_state_lookup,execution_frame_def] >>
  Cases_on `vt.vs_halted`
  >- fs[keep2_result_rel_def,lift_result_def,keep2_state_lookup,execution_frame_def] >>
  fs[] >> suspend "next"
QED

Resume ru45_run[next]:
  `ctx_labels_bound C us.vs_labels` by metis_tac[exec_block_preserves_labels] >>
  `?j a. frame_reach C fn root j a /\ is_terminator j.inst_opcode /\ step_inst fuel C j a = OK us` by metis_tac[] >>
  `active_inst fn j a /\ sue_frame_defined fn a` by metis_tac[sue_frame_reach_defined] >>
  `!b. lookup_block us.vs_current_bb fn.fn_blocks = SOME b ==> ?sp. eval_phis us b.bb_instructions = OK sp` by
    (rpt strip_tac >> irule ru_phi_source_success >> metis_tac[]) >>
  `!i z. enters_block fn us z /\ active_inst fn i z ==> frame_reach C fn root i z` by
    (rpt strip_tac >> irule (cj 3 frame_reach_rules) >> metis_tac[]) >>
  qpat_assum `!s t. _ ==> _` (qspecl_then [`us`,`vt`] mp_tac) >>
  simp[ETA_THM]
QED
Finalise ru45_run
