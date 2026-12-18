(*
 * MakeSSA (make_ssa_current_fn, the supply variant the O1 dispatcher runs)
 * keeps a function's runs and the states its frames reach.  The same
 * statements cover both O1 runs: on the first the input has no PHIs, on
 * the second it has the PHIs the first run built.
 *
 * The pass places pruned PHIs at iterated dominance frontiers, renames
 * along the dominator tree (the first definition of a variable keeps its
 * spelling, later ones take fresh supply names), and on PHI input cleans
 * up degenerate PHIs.  A run of the output matches the input's run block
 * for block; the renamed variables hold the values of the originals.
 *
 * Premises (make_ssa_precondition unfolds to the first seven): definite
 * assignment (fn_defs_reach_uses) makes every PHI value
 * defined at its predecessor's end; all_reachable makes the dominator tree
 * cover every block, so every block is renamed; fn_phi_operands_single_def
 * keeps the liveness the pass uses exact for the variables PHIs read;
 * fn_phis_cover_preds and first_block_no_phi make every PHI the input runs
 * resolvable, so the cleanup's NOP/ASSIGN collapse cannot make the output
 * run where the input fails.  On PHI input, fn_phi_outputs_single_def
 * confines a re-placed PHI for an existing PHI's output to that PHI's own
 * block, and fn_phis_non_degenerate keeps every existing PHI a PHI through
 * cleanup, so it defines its new name before the collapsed copy reads it.
 * Every PHI's operand labels are distinct CFG predecessors of its block,
 * so the PHI the output enters resolves to the input PHI's operand.
 *)
Theory makeSsaCurrentSim
Ancestors
  makeSsaCurrentPlacementDefs
  o1PassLift makeSsaDefs venomWf cfgWf venomInst irSupply
  unitShapeDefs o1PassContract makeSsaCurrentLockstep o1FrameLockstep
  makeSsaCurrentForwardBlock makeSsaCurrentEdgePrefix
  makeSsaCurrentSuccessorRelation makeSsaCurrentPrefixTransport
  venomExecSemantics passSimulationDefs simplifyCfgBypassRootedEntry
  makeSsaCurrentCopyPrefixRuntime makeSsaCurrentEntryPrefix list rich_list
  makeSsaCurrentReverseRuntime makeSsaCurrentExecRuntime

(* Terminating runs of the input and the output correspond. *)
Theorem make_ssa_current_fn_fn_bisim:
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') ==>
  fn_bisim fn fn'
Proof
  strip_tac >> suspend "assemble"
QED

(* Every state a frame of the output reaches corresponds to one a frame of
   the input reaches, with the same alloca frame and memory ranges. *)
Theorem make_ssa_current_fn_frame_sim:
  ctx_bisim C C' /\
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') ==>
  frame_sim L C C' fn fn'
Proof
  strip_tac >> drule_all make_ssa_current_fn_frame_lockstep >>
  simp[frame_lockstep_def] >> strip_tac >>
  simp[frame_sim_def] >> rpt strip_tac >>
  qpat_x_assum `!L. ?R. _` (qspec_then `L` strip_assume_tac) >>
  drule_all frame_reach_lockstep_rel >> strip_tac >>
  rename1 `R p (inst,st) sg (inst',st')` >>
  drule_all lockstep_rel >> strip_tac >>
  qexistsl_tac [`inst`, `st`] >> simp[] >>
  `execution_frame st' = execution_frame st` by fs[state_rel_def] >>
  `st'.vs_gas_readings = st.vs_gas_readings` by
    (qpat_x_assum `execution_frame st' = execution_frame st` mp_tac >>
     simp[stateFrameTheory.execution_frame_def,
          venomStateTheory.venom_state_component_equality]) >>
  Cases_on `p`
  >- (fs[] >> drule_all inst_mem_ranges_pair >> strip_tac >>
      `dalloca_no_wrap inst st ==> dalloca_no_wrap inst' st'` by
        (`LIST_REL (\op op'. op_rename sg op op' /\
            eval_operand op' st' = eval_operand op st)
            inst.inst_operands inst'.inst_operands` by
           (irule LIST_REL_op_rename_eval >> fs[inst_pair_def, state_rel_def]) >>
         fs[inst_pair_def, unitTransformDefsTheory.dalloca_no_wrap_def] >>
         rpt strip_tac >> gvs[listTheory.LIST_REL_CONS2] >> metis_tac[]) >>
      simp[mem_corr_def, call_corr_def] >>
      strip_tac >>
      `inst_wf inst` by
        (fs[contextCodegenRelTheory.active_inst_def, fn_inst_wf_def, listTheory.EVERY_MEM] >>
         metis_tac[listTheory.EL_MEM]) >>
      `?nm ops. inst.inst_operands = Label nm :: ops` by
        (gvs[inst_pair_def] >> fs[inst_wf_def] >> gvs[]) >>
      drule_all inst_pair_ops >>
      fs[ops_pair_def, inst_pair_def, venomExecSemanticsTheory.decode_invoke_def,
         AllCaseEqs(), listTheory.LIST_REL_CONS2, op_rename_label] >>
      `y = Label nm` by (Cases_on `y` >> gvs[op_rename_def]) >>
      gvs[] >> metis_tac[eval_operands_rel]) >>
  fs[] >> simp[mem_corr_def, call_corr_def,
    unitTransformDefsTheory.dalloca_no_wrap_def,
    unitMemInvTheory.inst_mem_ranges_def,
    contextCodegenRelTheory.source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def]
QED

Theorem current_prepared_run_forward[local]:
  !fuel raw raw' post post' done l old bb' pre copies.
  current_wf_phi_context s fn renamed s' A H events /\
  fn' = fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed /\
  entry_block fn = SOME eb /\ wf_function fn' /\ wf_ssa fn' /\ fn_inst_wf fn' /\
  lookup_block l fn.fn_blocks = SOME old /\
  lookup_block l fn'.fn_blocks = SOME bb' /\
  A l = current_block_annotations old pre /\
  LENGTH bb'.bb_instructions = LENGTH pre + LENGTH old.bb_instructions /\
  raw.vs_current_bb = l /\ raw'.vs_current_bb = l /\
  enters_block fn raw post /\ enters_block fn' raw' post' /\
  post.vs_inst_idx = LENGTH (collect_phis old.bb_instructions) /\
  copies = TAKE (LENGTH pre + LENGTH (collect_phis old.bb_instructions) -
    phi_prefix_length bb'.bb_instructions)
    (DROP (phi_prefix_length bb'.bb_instructions) bb'.bb_instructions) /\
  current_prefix_steps (PRE fuel) C copies post' done /\
  done.vs_inst_idx = LENGTH pre + LENGTH (collect_phis old.bb_instructions) /\
  current_cut_inv fn A renamed H events l
    (LENGTH (collect_phis old.bb_instructions)) post done /\
  strict_dom_vars_defined fn' done /\ fn_reachable fn' l /\
  done.vs_inst_idx <= LENGTH bb'.bb_instructions /\
  (!j x. j < done.vs_inst_idx /\ j < LENGTH bb'.bb_instructions /\
    MEM x (EL j bb'.bb_instructions).inst_outputs ==> IS_SOME (lookup_var x done)) /\
  terminates (run_blocks fuel C fn raw) ==>
  frame_result_rel (run_blocks fuel C fn raw) (run_blocks fuel C fn' raw')
Proof
  Induct >- simp[Once run_blocks_def, terminates_def] >>
  rpt gen_tac >> strip_tac >>
  `run_block fuel C old raw = exec_block fuel C old post` by
    (irule scfg_enters_block_run_block >> qexists `fn` >> simp[]) >>
  `run_block fuel C bb' raw' = exec_block fuel C bb' post'` by
    (irule scfg_enters_block_run_block >> qexists `fn'` >>
     conj_tac >- metis_tac[] >> asm_rewrite_tac[]) >>
  `post.vs_current_bb = l` by
    (qpat_x_assum `enters_block fn raw post` mp_tac >>
     simp[contextCodegenRelTheory.enters_block_def] >> rpt strip_tac >>
     drule venomExecProofsTheory.eval_phis_preserves_current_bb >> simp[]) >>
  `LENGTH (collect_phis old.bb_instructions) <= LENGTH old.bb_instructions` by
    simp[livenessTransferProofsTheory.current_collect_phis_length] >>
  `LENGTH (collect_phis old.bb_instructions) <= LENGTH (collect_phis old.bb_instructions)` by simp[] >>
  `post'.vs_inst_idx = phi_prefix_length bb'.bb_instructions` by
    (qpat_x_assum `enters_block fn' raw' post'` mp_tac >>
     qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
     simp[contextCodegenRelTheory.enters_block_def] >> rpt strip_tac >>
     fs[]) >>
  `exec_block fuel C bb' post' = exec_block fuel C bb' done` by
    (irule current_prefix_steps_exec_block >>
     qexists `DROP (LENGTH pre + LENGTH (collect_phis old.bb_instructions) -
       phi_prefix_length bb'.bb_instructions)
       (DROP post'.vs_inst_idx bb'.bb_instructions)` >>
     qexists `copies` >> conj_tac >- simp[TAKE_DROP] >> fs[]) >>
  drule_all current_cut_exec_block_forward >>
  disch_then (qspecl_then [`fuel`, `C`] mp_tac) >>
  Cases_on `exec_block fuel C old post` >>
  simp[IgnAsm `fn' = _`] >> rpt strip_tac >>
  qpat_x_assum `terminates _` mp_tac >>
  simp[run_blocks_unfold, terminates_def, IgnAsm `fn' = _`]
  >- suspend "ok" >>
  Cases_on `exec_block fuel C bb' done` >>
  fs[frame_result_rel_def, IgnAsm `fn' = _`]
QED

Resume current_prepared_run_forward[ok]:
  `t'.vs_halted = v.vs_halted` by
    fs[makeSsaCurrentCutInvTheory.current_cut_inv_def, state_rel_def,
       stateFrameTheory.execution_frame_def] >>
  Cases_on `v.vs_halted`
  >- (fs[makeSsaCurrentCutInvTheory.current_cut_inv_def, state_rel_def] >>
      simp[frame_result_rel_def]) >>
  simp[IgnAsm `fn' = _`] >>
  pure_rewrite_tac[GSYM terminates_def] >>
  `wf_function fn /\ fn_inst_wf fn` by
    fs[makeSsaCurrentWfSsaTheory.current_wf_phi_context_def] >>
  `MEM old fn.fn_blocks /\ old.bb_label = l` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
      venomExecProofsTheory.lookup_block_label] >>
  `v.vs_prev_bb = SOME l` by
    (drule cfgNormSupplySimTheory.supply_run_block_entry_control >>
     disch_then (qspecl_then [`raw`, `v`, `fuel`, `C`, `old`] mp_tac) >>
     simp[IgnAsm `fn' = _`]) >>
  `bb_well_formed old /\ EVERY inst_wf old.bb_instructions` by
    (fs[wf_function_def, fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  `MEM v.vs_current_bb (bb_succs old)` by
    (irule venomExecProofsTheory.exec_block_current_bb_in_succs >>
     reverse conj_tac
     >- (conj_tac
         >- (qpat_x_assum `bb_well_formed old` mp_tac >>
             simp[bb_well_formed_def]) >>
         qexistsl [`C`, `fuel`, `post`] >> simp[IgnAsm `fn' = _`]) >>
     qpat_x_assum `bb_well_formed old` mp_tac >>
     pure_rewrite_tac[bb_well_formed_def] >> rpt strip_tac >>
     `i < LENGTH old.bb_instructions` by decide_tac >>
     `i = PRE (LENGTH old.bb_instructions)` by metis_tac[] >> decide_tac) >>
  `fn_cfg_edge fn l v.vs_current_bb` by
    (simp[fn_cfg_edge_def] >> qexists `old` >> simp[]) >>
  `t'.vs_current_bb = v.vs_current_bb` by
    fs[makeSsaCurrentCutInvTheory.current_cut_inv_def, state_rel_def] >>
  `v.vs_current_bb = v.vs_current_bb` by simp[] >>
  drule_all current_cut_successor_prefix_relation >> strip_tac >>
  strip_tac >>
  `?next. enters_block fn v next` by
    (qpat_x_assum `terminates (run_blocks fuel C fn v)` mp_tac >>
     Cases_on `fuel` >- simp[Once run_blocks_def, terminates_def] >>
     simp[run_blocks_unfold, run_block_def, IgnAsm `fn' = _`] >>
     `(?st. eval_phis v old_h.bb_instructions = OK st) \/
      (?e. eval_phis v old_h.bb_instructions = Error e)` by
       metis_tac[venomExecSemanticsTheory.eval_phis_ok_or_error_defs] >>
     simp[terminates_def] >> strip_tac >>
     simp[contextCodegenRelTheory.enters_block_def] >> metis_tac[]) >>
  `next.vs_inst_idx = LENGTH (collect_phis old_h.bb_instructions)` by
    (qpat_x_assum `enters_block fn v next` mp_tac >>
     simp[contextCodegenRelTheory.enters_block_def] >> rpt strip_tac >>
     simp[makeSsaCurrentPrefixSuffixOwnerTheory.current_prefix_collect_length]) >>
  `MEM bb' fn'.fn_blocks /\ MEM bb'' fn'.fn_blocks` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `EVERY inst_wf bb'.bb_instructions /\ EVERY inst_wf bb''.bb_instructions` by
    (fs[fn_inst_wf_compute, EVERY_MEM] >> metis_tac[]) >>
  `?new_h. lookup_block v.vs_current_bb renamed = SOME new_h /\
    bb'' = if blocks_have_leading_phi fn.fn_blocks
      then simplify_current_phi_block new_h else new_h` by
    (qpat_x_assum `lookup_block v.vs_current_bb fn'.fn_blocks = _` mp_tac >>
     qpat_assum `fn' = _` SUBST1_TAC >>
     simp[makeSsaCurrentCleanupShapeTheory.current_cleanup_if_lookup] >>
     Cases_on `lookup_block v.vs_current_bb renamed` >> simp[] >> metis_tac[]) >>
  `phi_prefix_length new_h.bb_instructions = LENGTH pre' +
    LENGTH (collect_phis old_h.bb_instructions)` by
    (drule_all makeSsaCurrentPrefixSuffixOwnerTheory.current_prefix_actual_endpoint >> simp[]) >>
  `done.vs_current_bb = l` by
    fs[makeSsaCurrentCutInvTheory.current_cut_inv_def, state_rel_def] >>
  `bb'.bb_label = done.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_label] >>
  `lookup_block t'.vs_current_bb fn'.fn_blocks = SOME bb''` by metis_tac[] >>
  `fn_reachable fn' v.vs_current_bb` by
    (irule venomExecProofsTheory.fn_reachable_step >> qexists `l` >>
     conj_tac >- first_assum ACCEPT_TAC >>
     pure_rewrite_tac[fn_cfg_edge_def] >> qexists `bb'` >>
     simp[IgnAsm `fn' = _`] >>
     qpat_assum `t'.vs_current_bb = v.vs_current_bb`
       (fn th => pure_once_rewrite_tac[GSYM th]) >>
     irule venomExecProofsTheory.exec_block_current_bb_in_succs >>
     reverse conj_tac
     >- (conj_tac
         >- (qpat_assum `wf_function fn'` mp_tac >>
             pure_rewrite_tac[wf_function_def] >> strip_tac >>
             `bb_well_formed bb'` by metis_tac[] >>
             qpat_x_assum `bb_well_formed bb'` mp_tac >>
             pure_rewrite_tac[bb_well_formed_def] >> metis_tac[]) >>
         qexistsl [`C`, `fuel`, `done`] >> simp[IgnAsm `fn' = _`]) >>
     metis_tac[passSimulationPropsTheory.wf_non_terminator_prefix]) >>
  Cases_on `blocks_have_leading_phi fn.fn_blocks`
  >- suspend "cleaned" >>
  suspend "plain"
QED
Resume current_prepared_run_forward[cleaned]:
  `bb'' = simplify_current_phi_block new_h` by asm_rewrite_tac[] >>
  `fn' = fn with fn_blocks := simplify_current_phis_if T renamed` by
    asm_rewrite_tac[] >>
  `fn_reachable fn' done.vs_current_bb` by metis_tac[] >>
  qabbrev_tac `cs = TAKE
    (phi_prefix_length new_h.bb_instructions - phi_prefix_length bb''.bb_instructions)
    (DROP (phi_prefix_length bb''.bb_instructions) bb''.bb_instructions)` >>
  `cs = TAKE
    (phi_prefix_length new_h.bb_instructions - phi_prefix_length bb''.bb_instructions)
    (DROP (phi_prefix_length bb''.bb_instructions) bb''.bb_instructions)` by
    simp[Abbr `cs`] >>
  drule_all current_completed_edge_cleaned_prefix_total >> strip_tac >>
  `enters_block fn' t'
     (post'' with vs_inst_idx := phi_prefix_length bb''.bb_instructions)` by
    (pure_rewrite_tac[contextCodegenRelTheory.enters_block_def] >>
     qexistsl [`bb''`, `post''`] >> metis_tac[]) >>
  `cs = TAKE (LENGTH pre' + LENGTH (collect_phis old_h.bb_instructions) -
     phi_prefix_length bb''.bb_instructions)
     (DROP (phi_prefix_length bb''.bb_instructions) bb''.bb_instructions)` by
    metis_tac[] >>
  `current_prefix_steps fuel C
     (TAKE (LENGTH pre' + LENGTH (collect_phis old_h.bb_instructions) -
       phi_prefix_length bb''.bb_instructions)
       (DROP (phi_prefix_length bb''.bb_instructions) bb''.bb_instructions))
     (post'' with vs_inst_idx := phi_prefix_length bb''.bb_instructions) done'` by
    metis_tac[] >>
  qpat_assum `!post post' done fuel C. _`
    (drule_all_then strip_assume_tac) >>
  `!j. j < LENGTH cs ==> (EL j cs).inst_opcode = ASSIGN \/
      (EL j cs).inst_opcode = NOP` by
    (rpt strip_tac >>
     `j < phi_prefix_length new_h.bb_instructions -
       phi_prefix_length bb''.bb_instructions /\
      j < LENGTH (DROP (phi_prefix_length bb''.bb_instructions) bb''.bb_instructions)` by
       (qpat_x_assum `j < LENGTH cs` mp_tac >>
        simp[NoAsms, Abbr `cs`, LENGTH_TAKE_EQ, LENGTH_DROP, arithmeticTheory.MIN_DEF] >>
        rpt strip_tac >> decide_tac) >>
     `EL j cs = EL (phi_prefix_length bb''.bb_instructions + j) bb''.bb_instructions` by
       (qpat_assum `j < _ - _` mp_tac >>
        qpat_assum `j < LENGTH (DROP _ _)` mp_tac >>
        simp[NoAsms, Abbr `cs`, EL_TAKE, EL_DROP, arithmeticTheory.ADD_COMM]) >>
     pop_assum SUBST1_TAC >>
     `phi_prefix_length bb''.bb_instructions <=
        phi_prefix_length bb''.bb_instructions + j /\
      phi_prefix_length bb''.bb_instructions + j <
        phi_prefix_length new_h.bb_instructions` by decide_tac >>
     metis_tac[makeSsaCurrentLockstepShapeTheory.simplify_current_phi_block_layout]) >>
  `current_prefix_steps (PRE fuel) C cs
    (post'' with vs_inst_idx := phi_prefix_length bb''.bb_instructions) done'` by
    metis_tac[current_copy_prefix_steps_transport] >>
  first_x_assum irule >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`bb''`, `cs`, `done'`, `v.vs_current_bb`, `old_h`, `next`,
    `post'' with vs_inst_idx := phi_prefix_length bb''.bb_instructions`, `pre'`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume current_prepared_run_forward[plain]:
  `bb'' = new_h` by metis_tac[] >>
  `fn_reachable fn' done.vs_current_bb` by metis_tac[] >>
  drule_all current_completed_edge_plain_prefix_total >> strip_tac >>
  `enters_block fn' t'
     (post'' with vs_inst_idx := phi_prefix_length bb''.bb_instructions)` by
    (pure_rewrite_tac[contextCodegenRelTheory.enters_block_def] >>
     qexistsl [`bb''`, `post''`] >> metis_tac[]) >>
  `TAKE (LENGTH pre' + LENGTH (collect_phis old_h.bb_instructions) -
       phi_prefix_length bb''.bb_instructions)
       (DROP (phi_prefix_length bb''.bb_instructions) bb''.bb_instructions) = []` by
    (`LENGTH pre' + LENGTH (collect_phis old_h.bb_instructions) =
      phi_prefix_length bb''.bb_instructions` by metis_tac[] >>
     pop_assum (fn th => simp[NoAsms, th])) >>
  `current_prefix_steps (PRE fuel) C
    (TAKE (LENGTH pre' + LENGTH (collect_phis old_h.bb_instructions) -
       phi_prefix_length bb''.bb_instructions)
       (DROP (phi_prefix_length bb''.bb_instructions) bb''.bb_instructions))
    (post'' with vs_inst_idx := phi_prefix_length bb''.bb_instructions)
    (post'' with vs_inst_idx := phi_prefix_length bb''.bb_instructions)` by
    (qpat_assum `TAKE _ _ = []` (fn th => simp[NoAsms, th, current_prefix_steps_def])) >>
  qpat_assum `!post post' done fuel C. _`
    (drule_all_then strip_assume_tac) >>
  first_x_assum irule >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`bb''`, `[]`,
    `post'' with vs_inst_idx := phi_prefix_length bb''.bb_instructions`,
    `v.vs_current_bb`, `old_h`, `next`,
    `post'' with vs_inst_idx := phi_prefix_length bb''.bb_instructions`, `pre'`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  simp[NoAsms, current_prefix_steps_def] >>
  TRY (first_assum ACCEPT_TAC) >>
  disj1_tac >>
  `LENGTH pre' + LENGTH (collect_phis old_h.bb_instructions) =
    phi_prefix_length bb''.bb_instructions` by metis_tac[] >> decide_tac
QED
Finalise current_prepared_run_forward[local]

Theorem current_entry_run_forward[local]:
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') /\ fn_entry_state fn st /\
  terminates (run_blocks fuel C fn st) ==>
  frame_result_rel (run_blocks fuel C fn st) (run_blocks fuel C fn' st)
Proof
  strip_tac >>
  `?eb. entry_block fn = SOME eb` by
    (Cases_on `fn.fn_blocks` >> fs[fn_entry_state_def, fn_entry_label_def, entry_block_def]) >>
  `ctx_bisim C C` by metis_tac[simplifyCfgSimToolsTheory.ctx_bisim_refl] >>
  drule_all make_ssa_lockstep_phi_context >> strip_tac >>
  drule_all current_target_entry_prefix_initial >> strip_tac >>
  drule_all make_ssa_lockstep_entry_states >> strip_tac >>
  drule_all current_phi_context_entry_cut >> strip_tac >>
  `wf_function fn'` by metis_tac[o1MakeSsaStructuralShapeTheory.make_ssa_current_fn_wf_function] >>
  `fn_inst_wf fn'` by metis_tac[o1MakeSsaFormatsTheory.make_ssa_current_fn_inst_wf] >>
  `wf_ssa fn'` by
    (irule makeSsaCurrentWfSsaTheory.make_ssa_current_fn_wf_ssa >>
     qexistsl_tac [`fn`, `s`, `s'`] >>
     fs[make_ssa_precondition_def, IgnAsm `fn' = _`] >>
     conj_tac >- first_assum ACCEPT_TAC >> metis_tac[]) >>
  `st.vs_current_bb = eb.bb_label /\ st.vs_inst_idx = 0` by
    (Cases_on `fn.fn_blocks` >> fs[fn_entry_state_def, fn_entry_label_def, entry_block_def]) >>
  irule current_prepared_run_forward >>
  rpt conj_tac >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC >- metis_tac[] >>
  qexistsl_tac [`A`, `H`, `bb'`, `[]`, `st`, `events`, `eb.bb_label`, `eb`, `st`, `st`, `[]`, `renamed`, `s`, `s'`] >>
  simp[IgnAsm `fn' = _`, current_prefix_steps_def] >>
  conj_tac >- first_assum ACCEPT_TAC >> metis_tac[]
QED

Theorem current_exec_block_reverse[local]:
  !n st' st p inst inst' sg bb bb'.
  n = LENGTH bb'.bb_instructions - st'.vs_inst_idx /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks) /\
  lockstep_sim L C C fn fn' pos R /\ R p (inst,st) sg (inst',st') /\
  lookup_block st.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block st'.vs_current_bb fn'.fn_blocks = SOME bb' /\
  terminates (exec_block fuel C bb' st') ==>
  case exec_block fuel C bb' st' of
    OK t' => ?t. exec_block fuel C bb st = OK t /\
      execution_frame t' = execution_frame t /\
      t'.vs_current_bb = t.vs_current_bb /\ t'.vs_prev_bb = t.vs_prev_bb /\
      (!t1' j'. ~t'.vs_halted /\ enters_block fn' t' t1' /\
        active_inst fn' j' t1' ==>
        ?p j t1 sg1. enters_block fn t t1 /\ R p (j,t1) sg1 (j',t1'))
  | r => frame_result_rel (exec_block fuel C bb st) r
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  drule_all lockstep_rel >> strip_tac >>
  `get_instruction bb st.vs_inst_idx = SOME inst /\
   get_instruction bb' st'.vs_inst_idx = SOME inst'` by
    (imp_res_tac active_inst_at_lookup >> fs[get_instruction_def]) >>
  qpat_x_assum `terminates _` mp_tac >>
  simp[Once exec_block_def] >>
  Cases_on `step_inst fuel C inst' st'` >> simp[terminates_def]
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "abort"
  >> suspend "intret"
QED

Resume current_exec_block_reverse[halt]:
  simp[Once exec_block_def] >>
  `p` by metis_tac[step_inst_copy_not_intret] >> gvs[] >>
  Cases_on `inst'.inst_opcode = INVOKE`
  >- (`inst.inst_opcode = INVOKE` by fs[inst_pair_def] >>
      drule_all current_invoke_pair_halt_reverse >> strip_tac >>
      simp[Once exec_block_def, frame_result_rel_def]) >>
  drule_all lockstep_halt >> strip_tac >>
  simp[Once exec_block_def, frame_result_rel_def] >>
  fs[stateFrameTheory.execution_frame_def, venomStateTheory.venom_state_component_equality]
QED

Resume current_exec_block_reverse[abort]:
  simp[Once exec_block_def] >>
  `p` by metis_tac[current_step_copy_not_abort] >> gvs[] >>
  Cases_on `inst'.inst_opcode = INVOKE`
  >- (`inst.inst_opcode = INVOKE` by fs[inst_pair_def] >>
      drule_all current_invoke_pair_abort_reverse >> strip_tac >>
      simp[Once exec_block_def, frame_result_rel_def]) >>
  `inst.inst_opcode <> INVOKE` by (fs[inst_pair_def] >> metis_tac[]) >>
  drule_all current_exec_step_noninvoke_abort_pair >>
  disch_then (qspec_then `C` strip_assume_tac) >>
  simp[Once exec_block_def, frame_result_rel_def] >>
  fs[stateFrameTheory.execution_frame_def, venomStateTheory.venom_state_component_equality]
QED

Resume current_exec_block_reverse[intret]:
  simp[Once exec_block_def] >>
  `p` by metis_tac[step_inst_copy_not_intret] >> gvs[] >>
  `inst'.inst_opcode <> INVOKE` by metis_tac[step_inst_invoke_not_intret] >>
  drule_all lockstep_intret >> strip_tac >>
  simp[Once exec_block_def, frame_result_rel_def] >>
  fs[stateFrameTheory.execution_frame_def, venomStateTheory.venom_state_component_equality]
QED

Resume current_exec_block_reverse[ok]:
  Cases_on `is_terminator inst'.inst_opcode`
  >- suspend "term_ok"
  >> strip_tac >> suspend "next_ok"
QED

Resume current_exec_block_reverse[term_ok]:
  `p /\ inst'.inst_opcode <> INVOKE` by
    (conj_tac
     >- (spose_not_then (fn np =>
           qpat_assum `~p ==> _` (strip_assume_tac o C MP np)) >>
         qpat_assum `is_terminator inst'.inst_opcode` mp_tac >>
         qpat_assum `inst'.inst_opcode = _` (PURE_REWRITE_TAC o single) >>
         EVAL_TAC) >>
     irule venomExecProofsTheory.is_terminator_not_invoke >>
     first_assum ACCEPT_TAC) >> gvs[] >>
  drule_all lockstep_step >> strip_tac >>
  `is_terminator inst.inst_opcode` by (fs[inst_pair_def] >> metis_tac[]) >>
  pure_once_rewrite_tac[exec_block_def] >> simp[] >>
  Cases_on `v.vs_halted` >> simp[terminates_def, frame_result_rel_def] >>
  fs[stateFrameTheory.execution_frame_def, venomStateTheory.venom_state_component_equality] >>
  simp[Once exec_block_def, frame_result_rel_def] >> metis_tac[]
QED

Resume current_exec_block_reverse[next_ok]:
  `terminates (exec_block fuel C bb' (v with vs_inst_idx := SUC st'.vs_inst_idx))` by
    (gvs[] >> fs[terminates_def]) >>
  `v.vs_current_bb = st'.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  `?j'. active_inst fn' j' (v with vs_inst_idx := SUC st'.vs_inst_idx)` by
    (irule current_terminating_suffix_active >> simp[] >> metis_tac[]) >>
  `LENGTH bb'.bb_instructions - SUC st'.vs_inst_idx < n` by
    (fs[get_instruction_def, AllCaseEqs()] >> decide_tac) >>
  Cases_on `p`
  >- suspend "paired_next"
  >> suspend "copy_next"
QED

Resume current_exec_block_reverse[copy_next]:
  drule_all lockstep_copy >> strip_tac >>
  qpat_x_assum `!m. _` (qspec_then `LENGTH bb'.bb_instructions - SUC st'.vs_inst_idx` mp_tac) >>
  simp[] >>
  disch_then (drule_at (Pat `R _ _ _ _`)) >>
  simp[] >>
  `exec_block fuel C bb' st' =
   exec_block fuel C bb' (v with vs_inst_idx := SUC st'.vs_inst_idx)` by
    (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [exec_block_def])) >> simp[]) >>
  gvs[]
QED

Resume current_exec_block_reverse[paired_next]:
  Cases_on `inst'.inst_opcode = INVOKE`
  >- suspend "invoke_next"
  >> drule_all lockstep_step >> strip_tac >>
  gvs[] >> first_x_assum (qspec_then `j'` mp_tac) >> simp[] >> strip_tac >>
  suspend "ordinary_next"
QED

Resume current_exec_block_reverse[ordinary_next]:
  `~is_terminator inst.inst_opcode` by (fs[inst_pair_def] >> metis_tac[]) >>
  `t.vs_current_bb = st.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  qpat_x_assum `!m. _` (qspec_then `LENGTH bb'.bb_instructions - SUC st'.vs_inst_idx` mp_tac) >>
  simp[] >> disch_then (drule_at (Pat `R _ _ _ _`)) >> simp[] >>
  `exec_block fuel C bb' st' =
   exec_block fuel C bb' (v with vs_inst_idx := SUC st'.vs_inst_idx)` by
    (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [exec_block_def])) >> simp[]) >>
  `exec_block fuel C bb st =
   exec_block fuel C bb (t with vs_inst_idx := SUC st.vs_inst_idx)` by
    (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [exec_block_def])) >> simp[]) >>
  gvs[]
QED

Resume current_exec_block_reverse[invoke_next]:
  drule_all current_invoke_pair_resume_reverse >> strip_tac >>
  suspend "invoke_cont"
QED

Resume current_exec_block_reverse[invoke_cont]:
  `~is_terminator inst.inst_opcode` by (fs[inst_pair_def] >> gvs[is_terminator_def]) >>
  `t.vs_current_bb = st.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  qpat_x_assum `!m. _` (qspec_then `LENGTH bb'.bb_instructions - SUC st'.vs_inst_idx` mp_tac) >>
  simp[] >> disch_then (drule_at (Pat `R _ _ _ _`)) >> simp[] >>
  `exec_block fuel C bb' st' =
   exec_block fuel C bb' (v with vs_inst_idx := SUC st'.vs_inst_idx)` by
    (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [exec_block_def])) >> simp[]) >>
  `exec_block fuel C bb st =
   exec_block fuel C bb (t with vs_inst_idx := SUC st.vs_inst_idx)` by
    (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [exec_block_def])) >> simp[]) >>
  gvs[]
QED

Finalise current_exec_block_reverse[local]

Theorem current_run_blocks_reverse[local]:
  !fuel raw raw'.
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks) /\
  lockstep_sim L C C fn fn' pos R /\
  (!post' j'. enters_block fn' raw' post' /\ active_inst fn' j' post' ==>
    ?p j post sg. enters_block fn raw post /\ R p (j,post) sg (j',post')) /\
  terminates (run_blocks fuel C fn' raw') ==>
  frame_result_rel (run_blocks fuel C fn raw) (run_blocks fuel C fn' raw')
Proof
  Induct >- simp[Once run_blocks_def, terminates_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `terminates _` mp_tac >>
  simp[run_blocks_unfold] >>
  Cases_on `lookup_block raw'.vs_current_bb fn'.fn_blocks` >>
  simp[terminates_def] >>
  rename1 `lookup_block raw'.vs_current_bb fn'.fn_blocks = SOME bb'` >>
  mp_tac (Q.SPECL [`raw'`, `bb'.bb_instructions`] eval_phis_ok_or_error_defs) >>
  strip_tac >> simp[run_block_def, terminates_def] >>
  rename1 `eval_phis raw' bb'.bb_instructions = OK ph'` >>
  qmatch_goalsub_abbrev_tac `exec_block fuel C bb' post'` >>
  strip_tac >>
  `terminates (exec_block fuel C bb' post')` by
    (Cases_on `exec_block fuel C bb' post'` >> fs[terminates_def]) >>
  `enters_block fn' raw' post'` by
    (simp[contextCodegenRelTheory.enters_block_def, Abbr `post'`] >> metis_tac[]) >>
  `post'.vs_current_bb = raw'.vs_current_bb` by
    (simp[Abbr `post'`] >> metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb]) >>
  `?j'. active_inst fn' j' post'` by
    (irule current_terminating_suffix_active >> metis_tac[]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  `?bb. lookup_block raw.vs_current_bb fn.fn_blocks = SOME bb` by
    fs[contextCodegenRelTheory.enters_block_def] >>
  `post.vs_current_bb = raw.vs_current_bb` by
    (fs[contextCodegenRelTheory.enters_block_def] >>
     metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb]) >>
  `run_block fuel C bb raw = exec_block fuel C bb post` by
    (irule scfg_enters_block_run_block >> qexists `fn` >> simp[]) >>
  `lookup_block post.vs_current_bb fn.fn_blocks = SOME bb /\
   lookup_block post'.vs_current_bb fn'.fn_blocks = SOME bb'` by simp[] >>
  `LENGTH bb'.bb_instructions - post'.vs_inst_idx =
    LENGTH bb'.bb_instructions - post'.vs_inst_idx` by simp[] >>
  drule_all current_exec_block_reverse >> simp[] >> strip_tac >>
  suspend "results"
QED

Resume current_run_blocks_reverse[results]:
  pure_rewrite_tac[GSYM run_block_def] >>
  simp[] >>
  Cases_on `exec_block fuel C bb' post'` >> gvs[]
  >- suspend "ok_result" >>
  Cases_on `exec_block fuel C bb post` >> fs[frame_result_rel_def]
QED

Resume current_run_blocks_reverse[ok_result]:
  Cases_on `t.vs_halted`
  >- simp[frame_result_rel_def] >>
  simp[] >> first_x_assum irule >>
  conj_tac >- metis_tac[] >>
  fs[terminates_def]
QED

Finalise current_run_blocks_reverse[local]

Theorem current_entry_run_reverse[local]:
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') /\ fn_entry_state fn st /\
  terminates (run_blocks fuel C fn' st) ==>
  frame_result_rel (run_blocks fuel C fn st) (run_blocks fuel C fn' st)
Proof
  strip_tac >>
  `ctx_bisim C C` by metis_tac[simplifyCfgSimToolsTheory.ctx_bisim_refl] >>
  drule_all make_ssa_current_fn_frame_lockstep >>
  simp[frame_lockstep_def] >> strip_tac >>
  qpat_x_assum `!L. ?R. _` (qspec_then `st.vs_labels` strip_assume_tac) >>
  `wf_function fn'` by metis_tac[o1MakeSsaStructuralShapeTheory.make_ssa_current_fn_wf_function] >>
  irule current_run_blocks_reverse >>
  conj_tac >- fs[wf_function_def, fn_labels_def] >>
  conj_tac >- fs[wf_function_def, fn_labels_def] >>
  conj_tac >- simp[] >>
  qexistsl [`st.vs_labels`, `R`, `make_ssa_pos fn fn'`] >>
  simp[] >> rpt strip_tac >> drule lockstep_entry >> simp[]
QED

Resume make_ssa_current_fn_fn_bisim[assemble]:
  simp[fn_bisim_def] >>
  conj_tac
  >- (drule makeSsaCurrentPropsTheory.make_ssa_current_fn_metadata >>
      simp[fn_identity_metadata_eq_def]) >>
  conj_tac
  >- (irule (cj 2 makeSsaCurrentCfgTheory.make_ssa_current_fn_cfg) >>
      conj_tac >- fs[wf_function_def] >>
      qexistsl [`s`, `s'`] >> simp[]) >>
  rpt gen_tac >> strip_tac >> conj_tac >> rpt strip_tac
  >- (qexists `fuel` >> irule current_entry_run_forward >> simp[] >>
      qexistsl [`s`, `s'`] >> simp[]) >>
  qexists `fuel'` >> irule current_entry_run_reverse >> simp[] >>
  qexistsl [`s`, `s'`] >> simp[]
QED
Finalise make_ssa_current_fn_fn_bisim

(* The forward half at the input's fuel: the output finishes on the fuel
   the input took. *)
Theorem make_ssa_current_fn_fn_bisim_fuel:
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') ==>
  fn_bisim_fuel I fn fn'
Proof
  strip_tac >> drule_all make_ssa_current_fn_fn_bisim >>
  simp[fn_bisim_def, fn_bisim_fuel_def] >> rpt strip_tac >>
  irule current_entry_run_forward >> simp[] >>
  qexistsl [`s`, `s'`] >> simp[]
QED
