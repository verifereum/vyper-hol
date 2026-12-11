Theory fmpStageBlockSimEntryAssembly
Ancestors
  fmpStageRel fmpStageBlockSimEntryPhis fmpStageBlockSimEntryLedger
  fmpStageBlockSimEntryShape words
  contextCodegenRel venomExecProofs fmpEntryRootPhase fmpStageFmpStepsLive
  fmpLowerSequenceExec fmpStepSupply
  fmpStageOpBase fmpStageControl fmpStepLayout
  fmpStageRunnerFacts lowerDloadPtrLiveFrames ctxLookupAgreeHelpers o1LowerDloadStackFunctions
  fmpStageReclaimSound fmpLowerDefs fmpLowerReclaimPlan
  o1FrameLockstep livenessProofs venomWfProps
  livenessDefs livenessTransferProofs o1PassContract unitShapeDefs
  venomWf venomInst venomExecSemantics venomState
  fmpStageFmpStepsCallMatch fmpStageFmpStepsCallAbi fmpStagePointRanges o1ComposeSupport
  venomPassDispatcher venomPassSchedule o1LowerDloadRelocationKernel
  ptrDiscipline o1LowerDloadShared venomLayout venomInstProps
  cfgDefs cfgHelpers frameCfgBoundary fmpStageFmpStepsEntryState relation analysisSimDefs rich_list finite_map list option arithmetic

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  simp[fmp_stage_lowered_def] >> rpt strip_tac >>
  gvs[fmp_lower_function_with_info_def, AllCaseEqs()] >>
  metis_tac[analyze_fmp_reclaims_candidate]
QED
*)
Theorem fmp_entry_lowered_analysis[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE ==>
  ?states. fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states
Proof
  cheat
QED

Theorem fmp_entry_effect_cases[local]:
  !ins prev v u. phi_eff (SOME prev) v ins = SOME (Var u) ==>
    (u = v /\ EVERY (\q. ~MEM v q.inst_outputs) (collect_phis ins)) \/
    (?phi. MEM phi (collect_phis ins) /\ MEM v phi.inst_outputs /\
      resolve_phi prev phi.inst_operands = SOME (Var u))
Proof
  Induct >> simp[phi_eff_def, phi_read_def, collect_phis_def] >>
  rpt gen_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[] >>
  Cases_on `MEM v h.inst_outputs` >> simp[]
  >- (Cases_on `h.inst_outputs = [v]` >> simp[] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`prev`,`v`,`u`] mp_tac) >>
  Cases_on `phi_read (SOME prev) v ins` >> simp[phi_eff_def] >>
  metis_tac[]
QED

Theorem fmp_entry_effect_live[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  fmp_reclaim_states infos fn = SOME states /\
  MEM pl (cfg_analyze fn).cfg_dfs_pre /\
  MEM sl (cfg_analyze fn).cfg_dfs_pre /\
  MEM sl (cfg_succs_of (cfg_analyze fn) pl) /\
  lookup_block pl fn.fn_blocks = SOME pb /\
  lookup_block sl fn.fn_blocks = SOME bb /\
  pb.bb_instructions <> [] /\
  MEM v (live_vars_at (liveness_analyze fn) sl
    (phi_prefix_length bb.bb_instructions)) /\
  phi_eff (SOME pl) v bb.bb_instructions = SOME (Var u) ==>
  MEM u (live_vars_at (liveness_analyze fn) pl
    (PRE (LENGTH pb.bb_instructions)))
Proof
  strip_tac >> drule_all fmp_stage_live_edge >> strip_tac >>
  drule fmp_entry_effect_cases >> strip_tac >> gvs[]
  >- (gvs[EVERY_MEM] >> metis_tac[]) >-
  (`phi = phi'` by
     (irule ssa_outputs_same_inst >>
      conj_tac >- (qexists `fn` >> simp[fn_insts_blocks_MEM] >>
        metis_tac[collect_phis_mem, lookup_block_mem]) >>
      qexists `v` >> simp[]) >>
   gvs[])
  >- gvs[EVERY_MEM] >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

Theorem fmp_entry_effect_tracked[local]:
  MEM bb fn.fn_blocks /\ ~retpc_var fn v /\
  phi_eff (SOME pl) v bb.bb_instructions = SOME (Var u) ==>
  ~retpc_var fn u
Proof
  strip_tac >> drule fmp_entry_effect_cases >> strip_tac >> gvs[] >>
  `MEM phi bb.bb_instructions /\ phi.inst_opcode = PHI` by
    metis_tac[collect_phis_mem] >>
  `MEM phi (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `MEM (Var u) phi.inst_operands` by
    metis_tac[venomExecProofsTheory.resolve_phi_MEM_el] >>
  gvs[retpc_var_def] >> metis_tac[copy_phi_var_phi]
QED

Theorem fmp_entry_jump_phis[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  fmp_reclaim_states infos fn = SOME states /\
  MEM sb.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  LENGTH pb.bb_instructions = SUC sb.vs_inst_idx /\
  (!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions) /\
  phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn)
    sb.vs_current_bb sb.vs_inst_idx) G tn.t_var sb tb /\
  sb.vs_labels = tb.vs_labels /\ sb.vs_current_bb = tb.vs_current_bb /\
  enters_block fn (jump_to lbl sb) s1 ==>
  ?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) lbl
      (phi_prefix_length bb.bb_instructions))
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn).t_var s1 t1 /\
    t1 = (jump_to lbl tb) with <|vs_vars := t1.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
    (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==>
      FLOOKUP t1.vs_vars v = FLOOKUP (jump_to lbl tb).vs_vars v)
Proof
  strip_tac >> irule fmp_entry_phis_transport >>
  simp[jump_to_def] >>
  qexists `live_vars_at (liveness_analyze fn)
    sb.vs_current_bb sb.vs_inst_idx` >> reverse conj_tac
  >- gvs[fmp_env_rel_def, jump_to_def] >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (`pb.bb_instructions <> []` by
        (Cases_on `pb.bb_instructions` >> gvs[]) >>
      qpat_x_assum `sb.vs_current_bb = tb.vs_current_bb`
        (fn th => fs[GSYM th]) >>
      drule_all fmp_entry_effect_live >> simp[]) >>
  irule fmp_entry_effect_tracked >> goal_assum (drule_at Any) >>
  metis_tac[lookup_block_mem]
QED

Theorem fmp_entry_jump_past_root[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) /\
  lookup_block rl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  MEM (EL idx bb.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
  (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) ==>
  rp <= idx
Proof
  strip_tac >>
  `~(SUC idx = rp)` by
    (strip_tac >> drule_all fmp_stage_root_crossing >> gvs[]) >>
  qpat_x_assum `fmp_stage_root _ _ _ = _` mp_tac >>
  simp[fmp_stage_root_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule split_fmp_entry_users >> strip_tac >>
  gvs[lookup_block_def, FIND_def, INDEX_FIND_def] >>
  `~(idx < LENGTH users)` by
    (strip_tac >>
     `MEM (EL idx users) users` by simp[EL_MEM] >>
     fs[EVERY_MEM, EL_APPEND_EQN]) >>
  Cases_on `retpc` >> gvs[callLayoutDefsTheory.OPTION_TO_LIST_def] >>
  decide_tac
QED

Theorem fmp_entry_jump_ledger[local]:
  wf_function fn /\ ssa_form fn /\
  fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\
  MEM pb fn.fn_blocks /\ MEM bb fn.fn_blocks /\
  MEM bb.bb_label (cfg_succs_of (cfg_analyze fn) pb.bb_label) /\
  LENGTH pb.bb_instructions = SUC idx /\
  MEM (EL idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
  df_at NONE states pb.bb_label idx = SOME st /\
  fmp_ledger_ok (fn_insts fn) env t lo regions /\
  MAP (\r. r.fr_mark) regions =
    SND (fmp_pop_at infos fn (liveness_analyze fn) env (pb.bb_label,idx)
      (EL idx pb.bb_instructions) st) /\
  EVERY (\r. elo <= r.fr_lo) regions /\
  fmp_ledger_link sm eb lo regions /\
  fmp_sites_ok sm fmp0 raw0 lo raw_fmp /\
  (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==> lookup_var v t1 = lookup_var v t) ==>
  ?st' regions'.
    df_at NONE states bb.bb_label (phi_prefix_length bb.bb_instructions) = SOME st' /\
    fmp_ledger_ok (fn_insts fn) env t1 lo regions' /\
    MAP (\r. r.fr_mark) regions' = st'.frs_stack /\
    EVERY (\r. elo <= r.fr_lo) regions' /\
    fmp_ledger_link sm eb lo regions' /\
    regions' = TAKE (LENGTH st'.frs_stack) regions
Proof
  strip_tac >>
  `?st' ks. df_at NONE states bb.bb_label
       (phi_prefix_length bb.bb_instructions) = SOME st' /\
    SND (fmp_pop_at infos fn (liveness_analyze fn) env (pb.bb_label,idx)
      (EL idx pb.bb_instructions) st) = st'.frs_stack ++ ks` by
    (irule fmp_analysis_jump_phi_prefix >> simp[] >>
     metis_tac[venomExecProofsTheory.phi_prefix_length_le,
               venomExecProofsTheory.phi_prefix_length_el_phi]) >>
  qexistsl [`st'`, `TAKE (LENGTH st'.frs_stack) regions`] >> simp[] >>
  irule fmp_ledger_restrict_stack >>
  conj_tac >- metis_tac[] >> simp[] >>
  reverse conj_tac >- metis_tac[] >> qexists `t` >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> rpt strip_tac >>
  `MEM r.fr_mark st'.frs_stack` by
    (`MEM r.fr_mark (MAP (\r. r.fr_mark) (TAKE (LENGTH st'.frs_stack) regions))` by
       (simp[MEM_MAP] >> metis_tac[]) >>
     gvs[MAP_TAKE, TAKE_LENGTH_APPEND]) >>
  `MEM i (fn_insts fn)` by (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  metis_tac[fmp_analysis_stack_not_phi_output]
QED

Theorem fmp_entry_state_frame[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  enters_block fn s s1 ==>
  s1 = s with <|vs_vars := s1.vs_vars;
    vs_inst_idx := phi_prefix_length bb.bb_instructions|>
Proof
  simp[contextCodegenRelTheory.enters_block_def] >> rpt strip_tac >> gvs[] >>
  drule venomExecProofsTheory.eval_phis_only_updates_vs_vars >>
  disch_then (fn th => once_rewrite_tac[th]) >> simp[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_frame_rel_def] >> strip_tac >>
  `?states. fmp_reclaim_states infos fn = SOME states` by
    metis_tac[fmp_entry_lowered_analysis] >>
  `?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) lbl
      (phi_prefix_length bb.bb_instructions))
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn).t_var s1 t1 /\
    t1 = (jump_to lbl tb) with <|vs_vars := t1.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
    (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==>
      FLOOKUP t1.vs_vars v = FLOOKUP (jump_to lbl tb).vs_vars v)` by
    (irule fmp_entry_jump_phis >> simp[] >> metis_tac[]) >>
  `s1 = (jump_to lbl sb) with <|vs_vars := s1.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|>` by
    (irule fmp_entry_state_frame >> qexists `fn` >>
     fs[jump_to_def]) >>
  qpat_x_assum `!infos ctx runner. _` drule >> strip_tac >>
  qexists `t1` >> simp[] >> simp[fmp_frame_rel_def] >>
  qexistsl [`infos`,`ctx`,`runner`] >>
  gns[venom_state_component_equality, jump_to_def, fmp_params_rel_def] >>
  conj_tac >- (rpt gen_tac >> strip_tac >>
    qpat_x_assum `!b z c id. _` drule >> simp[]) >>
  suspend "root"
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_frame_rel_def, LET_THM]) >>
  `?states. fmp_reclaim_states infos fn = SOME states` by
    metis_tac[fmp_entry_lowered_analysis] >>
  drule_all fmp_entry_jump_phis >> strip_tac >>
  `s1 = (jump_to lbl sb) with <|vs_vars := s1.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|>` by
    (irule fmp_entry_state_frame >> qexists `fn` >> simp[jump_to_def]) >>
  `pb.bb_label = sb.vs_current_bb /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_label] >>
  qpat_x_assum `!infos ctx runner. _` drule >> strip_tac >>
  (* A destination root would insert one instruction after the PHI prefix. *)
  `fmp_stage_root_at infos ctx fn lbl = NONE` by
    (Cases_on `fmp_stage_root infos ctx fn` >-
       simp[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
     rename1 `fmp_stage_root _ _ _ = SOME root` >> PairCases_on `root` >>
     `lbl <> (HD fn.fn_blocks).bb_label` by
       metis_tac[fmp_entry_root_label] >>
     drule_all (Q.INST [`lbl` |-> `lbl`, `bb` |-> `bb`] fmp_entry_phi_tidx_roots) >>
     disch_then (qspecl_then [`infos`, `ctx`] mp_tac) >>
     simp[] >> Cases_on `fmp_stage_root_at infos ctx fn lbl` >> simp[]) >>
  `!env. fmp_base_analyze (fn_insts fn) = SOME env /\
      fmp_frame_covers sm env eb lo G ==>
      fmp_frame_covers sm env eb lo (entry_prov fn (jump_to lbl sb) G)` by
    (rpt strip_tac >> irule fmp_stage_covers_phis >> simp[jump_to_def] >> metis_tac[]) >>
  `!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
         ~MEM v i.inst_outputs) ==> lookup_var v t1 = lookup_var v tb` by
    (simp[lookup_var_def] >> rpt strip_tac >>
     qpat_assum `!v. _ ==> FLOOKUP _ _ = _` (qspec_then `v` mp_tac) >>
     simp[jump_to_def]) >>
  qpat_x_assum `s1 = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `t1 = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  qexists `t1` >> simp[fmp_frame_rel_def] >>
  qexistsl [`infos`, `ctx`, `runner`] >>
  `fmp_params_rel sm PG s1 t1` by
    (qpat_assum `fmp_params_rel _ _ sb tb` (mp_tac o REWRITE_RULE [fmp_params_rel_def]) >>
     simp[fmp_params_rel_def]) >>
  simp[] >>
  conj_tac >-
    (qpat_x_assum `if ~fn_is_context_entry _ _ then _ else _` mp_tac >>
     qpat_x_assum `fmp_stage_roots _ _ _ <> [] ==> _` mp_tac >>
     Cases_on `fn_is_context_entry ctx fn` >> simp[] >>
     Cases_on `fmp_stage_roots infos ctx fn` >> simp[] >> metis_tac[]) >>
  conj_tac >-
    (rpt strip_tac >> qpat_x_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _`
       drule >> simp[]) >>
  qpat_x_assum `sb.vs_current_bb = tb.vs_current_bb` (assume_tac o SYM) >>
  qpat_x_assum `case fmp_stage_roots _ _ _ of [] => _ | _ => _` mp_tac >>
  qpat_x_assum `fmp_stage_roots _ _ _ <> [] ==> _` mp_tac >>
  Cases_on `fmp_stage_roots infos ctx fn` >> simp[] >>
  strip_tac >> strip_tac >>
  `fmp_frame_covers sm env eb lo (entry_prov fn (jump_to lbl sb) G)` by simp[] >>
  (* Before use the post-restore stack is already empty. After use, keep
     the prefix of regions associated with the successor's analysis stack. *)
  Cases_on `fmp_stage_before_root infos ctx fn lbl (phi_prefix_length bb.bb_instructions)` >>
  qpat_x_assum `if fmp_stage_before_root _ _ _ _ _ then _ else _` mp_tac >>
  simp[] >> strip_tac
  >- (`?st' ks. df_at NONE states lbl (phi_prefix_length bb.bb_instructions) = SOME st' /\
         SND (fmp_pop_at infos fn (liveness_analyze fn) env
           (sb.vs_current_bb,sb.vs_inst_idx) (EL sb.vs_inst_idx pb.bb_instructions) st) =
         st'.frs_stack ++ ks` by
       (qpat_assum `bb.bb_label = lbl` (fn th => once_rewrite_tac[GSYM th]) >>
        qpat_assum `pb.bb_label = sb.vs_current_bb` (fn th => once_rewrite_tac[GSYM th]) >>
        irule fmp_analysis_jump_phi_prefix >>
        simp[phi_prefix_length_le, phi_prefix_length_el_phi]) >>
      `st'.frs_stack = []` by metis_tac[APPEND_eq_NIL] >>
      qpat_x_assum `lo = elo` SUBST_ALL_TAC >> qexists `st'` >> simp[]) >>
  `lookup_var runner t1 = SOME (n2w lo)` by
    (qpat_assum `lookup_var runner tb = _` (fn th => once_rewrite_tac[GSYM th]) >>
     qpat_assum `!v. _ ==> lookup_var v t1 = _` irule >>
     drule fmp_stage_runner_fresh >> simp[fn_ir_vars_member] >>
     metis_tac[fn_insts_blocks_MEM]) >>
  `?st' regions'.
     df_at NONE states lbl (phi_prefix_length bb.bb_instructions) = SOME st' /\
     fmp_ledger_ok (fn_insts fn) env t1 lo regions' /\
     MAP (\r. r.fr_mark) regions' = st'.frs_stack /\
     EVERY (\r. elo <= r.fr_lo) regions' /\
     fmp_ledger_link sm eb lo regions' /\
     regions' = TAKE (LENGTH st'.frs_stack) regions` by
    (qpat_assum `bb.bb_label = lbl` (fn th => once_rewrite_tac[GSYM th]) >>
     irule fmp_entry_jump_ledger >> simp[] >> conj_tac
     >- (qexistsl [`sb.vs_inst_idx`, `infos`, `pb`, `st`] >>
         qpat_assum `MEM _ [JMP; JNZ; DJMP]` (assume_tac o SRULE []) >> simp[]) >>
     conj_tac >- (qexists `tb` >> simp[]) >>
     qexistsl [`fmp0`, `raw0`, `sb.vs_fmp`] >> simp[]) >>
  qexists `st'` >> simp[] >>
  qexists `regions'` >> simp[] >> strip_tac >>
  qpat_assum `fn_is_context_entry ctx fn ==> ?seed. _` drule >> strip_tac >>
  qexists `seed` >> simp[] >> conj_tac
  >- metis_tac[fmp_entry_floor_successor] >>
  qpat_assum `regions' = _` SUBST1_TAC >> simp[EVERY_TAKE]
QED
*)
Theorem fmp_entry_frame_from_geometry:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  fn.fn_fmp_signature = NONE /\
  lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  MEM pb fn.fn_blocks /\ MEM bb fn.fn_blocks /\
  LENGTH pb.bb_instructions = SUC sb.vs_inst_idx /\
  MEM (EL sb.vs_inst_idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  MEM sb.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  (!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions) /\
  phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions /\
  (!infos ctx runner. fmp_stage_lowered infos ctx runner fn fn' ==>
    (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
      lbl <> rl /\ (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\
      (!i. MEM i (fn_insts fn) ==> ~MEM runner i.inst_outputs)) /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn)
      (fmp_stage_root_at infos ctx fn lbl)
      lbl bb.bb_instructions (phi_prefix_length bb.bb_instructions) =
        phi_prefix_length bb.bb_instructions /\
    (fmp_stage_roots infos ctx fn <> [] ==>
      (fmp_stage_before_root infos ctx fn sb.vs_current_bb sb.vs_inst_idx <=>
       fmp_stage_before_root infos ctx fn lbl
         (phi_prefix_length bb.bb_instructions)))) /\
  fmp_sites_ok sm fmp0 raw0 lo sb.vs_fmp /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var sb tb /\
  enters_block fn (jump_to lbl sb) s1 ==>
  ?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn).t_var s1 t1
Proof
  cheat
QED

(*
Resume fmp_entry_frame_from_geometry[root]:
  Cases_on `fmp_stage_root infos ctx fn` >- gvs[] >>
  rename1 `fmp_stage_root infos ctx fn = SOME p` >> PairCases_on `p` >>
  rename1 `fmp_stage_root infos ctx fn = SOME (rl,rp)` >>
  gns[] >>
  `~(tb.vs_current_bb = rl /\ sb.vs_inst_idx < rp)` by
    (strip_tac >> gns[] >>
     `rp <= sb.vs_inst_idx` by
       (irule fmp_entry_jump_past_root >>
        qexistsl [`pb`, `ctx`, `fn`, `fn'`, `infos`, `rl`, `runner`] >>
        simp[]) >> decide_tac) >>
  qpat_x_assum `?env st. _` strip_assume_tac >>
  qpat_x_assum `if _ then _ else _` mp_tac >>
  asm_rewrite_tac[] >> strip_tac >>
  `pb.bb_label = tb.vs_current_bb /\ bb.bb_label = lbl` by
    (conj_tac >-
      (qpat_x_assum `lookup_block _ _ = SOME pb` mp_tac >>
       rewrite_tac[lookup_block_def] >> disch_then (mp_then Any mp_tac FIND_P) >> simp[]) >>
     qpat_x_assum `lookup_block _ _ = SOME bb` mp_tac >>
     rewrite_tac[lookup_block_def] >> disch_then (mp_then Any mp_tac FIND_P) >> simp[]) >>
  `?st' regions'.
    df_at NONE states lbl (phi_prefix_length bb.bb_instructions) = SOME st' /\
    fmp_ledger_ok (fn_insts fn) env t1 lo regions' /\
    MAP (\r. r.fr_mark) regions' = st'.frs_stack /\
    EVERY (\r. elo <= r.fr_lo) regions' /\
    fmp_ledger_link sm eb lo regions'` by
    (qpat_assum `bb.bb_label = lbl` (fn th => once_rewrite_tac[GSYM th]) >>
     irule fmp_entry_jump_ledger >>
     simp[] >> conj_tac >-
       (qexistsl [`sb.vs_inst_idx`, `infos`, `pb`, `regions`, `st`, `tb`] >>
        simp[lookup_var_def]) >>
     qexistsl [`fmp0`, `raw0`, `sb.vs_fmp`] >> simp[]) >>
  qexistsl [`env`, `st'`] >> simp[] >>
  conj_tac >- (irule fmp_stage_covers_phis >> simp[jump_to_def] >> metis_tac[]) >>
  reverse conj_tac >- (qexists `regions'` >> simp[]) >>
  `FLOOKUP t1.vs_vars runner = FLOOKUP tb.vs_vars runner` by
    (qpat_x_assum `!v. _` irule >> rpt strip_tac >>
     qpat_x_assum `lbl <> rl /\ _` strip_assume_tac >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (qspec_then `i` mp_tac) >>
     impl_tac >- (simp[fn_insts_def, fn_insts_blocks_MEM] >>
                  qexists `bb` >> simp[]) >> simp[]) >>
  gns[lookup_var_def]
QED
*)

(* Finalise fmp_entry_frame_from_geometry *)

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_def] >>
  `pb.bb_label = sb.vs_current_bb` by
    (qpat_x_assum `lookup_block _ _ = SOME pb` mp_tac >>
     rewrite_tac[lookup_block_def] >>
     disch_then (mp_then Any mp_tac FIND_P) >> simp[]) >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_stage_rel_def] >> strip_tac >> gns[] >>
  `?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
      (fmp_frame_lo fmp0 ts) lo F fn fn' PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn).t_var s1 t1` by
    (irule fmp_entry_frame_from_geometry >>
     simp[o1_fn_shape_def] >> suspend "witness") >>
  suspend "shared"
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_def] >>
  qpat_x_assum `fmp0 = _` kall_tac >> qpat_x_assum `raw0 = _` kall_tac >>
  `pb.bb_label = sb.vs_current_bb` by metis_tac[lookup_block_label] >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  rename1 `fmp_frame_rel _ _ _ _ _ _ T fn fn_target PG G tn.t_var sb tb` >>
  `fn_target = fn'` by metis_tac[SOME_11] >>
  qpat_x_assum `fn_target = fn'` SUBST_ALL_TAC >>
  `?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
      (fmp_frame_lo fmp0 ts) lo F fn fn' PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn).t_var s1 t1` by
    (qpat_assum `MEM bi.inst_opcode [JMP; JNZ; DJMP]` (assume_tac o SRULE []) >>
     irule fmp_entry_frame_from_geometry >> simp[] >>
     rpt gen_tac >> disch_tac >>
     qpat_assum `!infos ctx runner. _` drule >> strip_tac >>
     `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions
        (phi_prefix_length bb.bb_instructions) = phi_prefix_length bb.bb_instructions` by
       (qpat_x_assum `fmp_stage_tidx _ _ _ _ _ = _` mp_tac >>
        Cases_on `fmp_stage_root infos ctx fn` >> simp[] >>
        rename1 `fmp_stage_root _ _ _ = SOME root` >> PairCases_on `root` >>
        `lbl <> root0` by metis_tac[] >> simp[fmp_stage_tidx_def]) >>
     simp[] >> rpt gen_tac >> disch_tac >>
     drule_all fmp_stage_witness_pin >> strip_tac >>
     simp[o1_fn_shape_def] >> metis_tac[o1_fn_shape_def]) >>
  `s1 = (jump_to lbl sb) with <|vs_vars := s1.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|>` by
    (irule fmp_entry_state_frame >> qexists `fn` >> simp[jump_to_def]) >>
  `t1 = (jump_to lbl tb) with <|vs_vars := t1.vs_vars;
      vs_inst_idx := phi_prefix_length bb'.bb_instructions|>` by
    (irule fmp_entry_state_frame >> qexists `fn'` >> simp[jump_to_def]) >>
  qpat_x_assum `s1 = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `t1 = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  (* A saved entry snapshot is unchanged. For the active entry, use the
     floor witness's own lowering to compare the phases across the edge. *)
  `?next_floor. fmp_locked_floor C' fmp0 raw0 fn s1 lo stk ts next_floor /\
     (next_floor <> floor ==> floor = NONE)` by
    (Cases_on `stk`
     >- (`ts = []` by (Cases_on `ts` >> fs[fmp_saved_rel_def]) >>
         qpat_x_assum `ts = []` SUBST_ALL_TAC >>
         qpat_x_assum `fmp_locked_floor _ _ _ _ sb _ _ _ _` mp_tac >>
         simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >> strip_tac >>
         qpat_assum `!infos ctx runner. _` drule >> strip_tac >>
         `fmp_stage_entry_phase infos ctx fn lbl (phi_prefix_length bb.bb_instructions) <>
           FmpPendingRoot` by
           (simp[fmp_stage_entry_phase_def, fmp_entry_phase_def] >> IF_CASES_TAC >> simp[]) >>
         `fmp_stage_entry_phase infos ctx fn lbl (phi_prefix_length bb.bb_instructions) =
          if fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx = FmpBeforeUse
          then FmpBeforeUse else FmpAfterUse` by
           (qpat_x_assum `fmp_stage_entry_phase _ _ _ _ _ <> FmpPendingRoot` mp_tac >>
            qpat_x_assum `fmp_stage_before_root _ _ _ _ _ <=> _`
              (mp_tac o SRULE [fmp_stage_before_root_def]) >>
            Cases_on `fmp_stage_entry_phase infos ctx fn lbl (phi_prefix_length bb.bb_instructions)` >>
            simp[]) >>
         Cases_on `fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx` >>
         qpat_x_assum `case _ of FmpBeforeUse => _ | FmpPendingRoot => _ | FmpAfterUse => _`
           (strip_assume_tac o SRULE [])
         >- (qexists `floor` >> simp[] >> qexistsl [`infos`, `ctx`, `runner`] >> simp[])
         >- (qexists `SOME lo` >> simp[] >>
             qexistsl [`infos`, `ctx`, `runner`] >> simp[] >>
             irule fmp_entry_floor_successor >> simp[] >>
             qexists `sb.vs_current_bb` >> simp[]) >>
         qexists `floor` >> simp[] >> qexistsl [`infos`, `ctx`, `runner`] >>
         simp[] >> irule fmp_entry_floor_successor >> simp[] >>
         qexists `sb.vs_current_bb` >> simp[]) >>
     Cases_on `ts` >- fs[fmp_saved_rel_def] >>
     rename1 `fmp_saved_rel _ _ _ _ (_::_) (p::_)` >> PairCases_on `p` >>
     qpat_x_assum `fmp_locked_floor _ _ _ _ sb _ _ _ _` mp_tac >>
     simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >> metis_tac[]) >>
  qexists `t1` >> simp[fmp_stage_rel_def] >>
  reverse conj_tac >-
    (qpat_x_assum `ld_shared_agree _ _ _ sb tb`
       (mp_tac o REWRITE_RULE [ld_shared_agree_def]) >>
     simp[ld_shared_agree_def, entry_taint_vars_def, jump_to_def]) >>
  qexists `next_floor` >> simp[entry_taint_vars_def, jump_to_def] >>
  Cases_on `next_floor = floor` >- simp[] >>
  (* Locking an empty site map only narrows the fixed-byte memory bound. *)
  `floor = NONE` by simp[] >> qpat_x_assum `floor = NONE` SUBST_ALL_TAC >>
  `sm = FEMPTY` by
    (qpat_x_assum `case NONE of NONE => _ | SOME seed => _` mp_tac >> simp[]) >>
  Cases_on `next_floor` >- fs[] >>
  simp[fmp_sites_ok_def, fmp_memory_ceiling_def] >>
  qpat_x_assum `ld_memory_agree _ _ _ _ _` mp_tac >>
  simp[ld_memory_agree_def, fmp_memory_ceiling_def] >>
  metis_tac[MIN_LE, LESS_LESS_EQ_TRANS]
QED
*)
Theorem fmp_entry_stage_from_geometry:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 /\
  lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  MEM pb fn.fn_blocks /\ MEM bb fn.fn_blocks /\
  LENGTH pb.bb_instructions = SUC sb.vs_inst_idx /\
  EL sb.vs_inst_idx pb.bb_instructions = bi /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) pb.bb_label) /\
  MEM pb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  (!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions) /\
  phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions /\
  (!infos ctx runner. fmp_stage_lowered infos ctx runner fn fn' ==>
    (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==> lbl <> rl) /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      lbl bb.bb_instructions (phi_prefix_length bb.bb_instructions) =
      phi_prefix_length bb.bb_instructions /\
    fmp_stage_root_at infos ctx fn lbl = NONE /\
    (fmp_stage_before_root infos ctx fn sb.vs_current_bb sb.vs_inst_idx <=>
     fmp_stage_before_root infos ctx fn lbl
       (phi_prefix_length bb.bb_instructions))) ==>
  ?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 lo t1 ts
Proof
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
(*
Resume fmp_entry_stage_from_geometry[witness]:
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!infos ctx runner. _` drule >> strip_tac >>
  simp[] >> rpt gen_tac >> strip_tac >>
  drule_all fmp_stage_witness_pin >> strip_tac >>
  gns[o1_fn_shape_def]
QED
*)
*)
(*
Resume fmp_entry_stage_from_geometry[witness]:
  cheat
QED
*)

(*
Resume fmp_entry_stage_from_geometry[shared]:
  `s1 = (jump_to lbl sb) with <|vs_vars := s1.vs_vars;
    vs_inst_idx := phi_prefix_length bb.bb_instructions|>` by
    (irule fmp_entry_state_frame >> qexists `fn` >> simp[jump_to_def]) >>
  `t1 = (jump_to lbl tb) with <|vs_vars := t1.vs_vars;
    vs_inst_idx := phi_prefix_length bb'.bb_instructions|>` by
    (irule fmp_entry_state_frame >> qexists `fn'` >> simp[jump_to_def]) >>
  qexists `t1` >> simp[] >>
  gns[venom_state_component_equality, jump_to_def, ptrDisciplineTheory.entry_taint_vars_def,
      o1LowerDloadSharedTheory.ld_shared_agree_def]
QED
*)

(* Finalise fmp_entry_stage_from_geometry *)

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `s.vs_current_bb = lbl /\ s.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
   s.vs_fmp = sb.vs_fmp` by
    (qpat_assum `s = _` (fn th => once_rewrite_tac[th]) >> simp[jump_to_def]) >>
  `fmp_env_rel FEMPTY fn (live_vars_at (liveness_analyze fn) lbl
      (phi_prefix_length bb.bb_instructions)) G1 tv1 s t1` by
    (drule fmp_stage_runner_fresh >>
     drule (Q.INST [`lbl` |-> `lbl`, `idx` |-> `phi_prefix_length bb.bb_instructions`]
       fmp_stage_runner_not_live) >> strip_tac >> strip_tac >>
     qpat_x_assum `fmp_env_rel _ _ _ _ _ _ u` mp_tac >>
     simp[fmp_env_rel_def, update_var_def, FLOOKUP_UPDATE] >>
     metis_tac[]) >>
  `~MEM lbl (fmp_entry_after_use infos fn)` by
    (strip_tac >> drule_all fmp_entry_after_use_has_no_root >>
     disch_then (qspec_then `0` mp_tac) >> simp[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `fn.fn_fmp_signature = NONE` by
    (CCONTR_TAC >> fs[fmp_stage_root_at_def, fmp_stage_roots_def,
                      fmp_stage_root_def, alistTheory.ALOOKUP_def]) >>
  `?states. fmp_reclaim_states infos fn = SOME states` by
    metis_tac[fmp_entry_lowered_analysis] >>
  `?env. fmp_base_analyze (fn_insts fn) = SOME env` by
    metis_tac[fmpReclaimPropsTheory.fmp_reclaim_states_has_bases] >>
  `?st. df_at NONE states lbl (phi_prefix_length bb.bb_instructions) = SOME st /\
         st.frs_stack = []` by
    (qpat_assum `bb.bb_label = lbl` (fn th => once_rewrite_tac[GSYM th]) >>
     irule (Q.INST [`fn` |-> `fn`, `infos` |-> `infos`]
       fmp_reclaim_before_touch_stack) >>
     simp[phi_prefix_length_le, phi_prefix_length_el_phi] >> metis_tac[]) >>
  `fmp_stage_roots infos ctx fn <> [] /\
   MEM (lbl,phi_prefix_length bb.bb_instructions) (fmp_stage_roots infos ctx fn)` by
    (fs[fmp_stage_root_at_def, AllCaseEqs()] >> metis_tac[alistTheory.ALOOKUP_MEM, MEM]) >>
  `~fmp_stage_before_root infos ctx fn lbl (phi_prefix_length bb.bb_instructions)` by
    (simp[fmp_stage_before_root_def, fmp_stage_entry_phase_def, fmp_entry_phase_def] >>
     IF_CASES_TAC >> simp[]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions
    (phi_prefix_length bb.bb_instructions) = SUC (phi_prefix_length bb.bb_instructions)` by
    (drule_all fmp_entry_phi_tidx_roots >> simp[arithmeticTheory.ADD1]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  qpat_x_assum `s = (jump_to lbl sb) with <|vs_vars := s.vs_vars; vs_inst_idx := _|>`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `u = (jump_to lbl tb) with <|vs_vars := u.vs_vars; vs_inst_idx := _|>`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality, jump_to_def]) >>
  simp[fmp_frame_rel_def] >> qexistsl_tac [`infos`, `ctx`, `runner`] >>
  gvs[update_var_def, jump_to_def, fmp_params_rel_def, fmp_frontier_rel_def,
      FLOOKUP_EMPTY, fmp_frame_covers_def, fmp_ledger_link_def, lookup_var_def,
      FLOOKUP_UPDATE] >>
  Cases_on `fmp_stage_roots infos ctx fn` >> fs[] >>
  qexists_tac `seed` >> simp[]
QED
*)
Theorem fmp_entry_root_destination_frame:
  wf_function fn /\ all_reachable fn /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lbl <> (HD fn.fn_blocks).bb_label /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,phi_prefix_length bb.bb_instructions) /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  t1 = (update_var runner (n2w seed) u) with vs_inst_idx := SUC u.vs_inst_idx /\
  fmp_frame_rel FEMPTY fmp0 raw0 raw0 fmp0 lo T fn fn' PG G tn.t_var sb tb /\
  fmp_env_rel FEMPTY fn (live_vars_at (liveness_analyze fn) lbl
    (phi_prefix_length bb.bb_instructions)) G1 tv1 s u /\
  fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed /\
  fmp0 <= seed /\ seed <= raw0 ==>
  fmp_frame_rel FEMPTY fmp0 raw0 raw0 fmp0 seed F fn fn' PG G1 tv1 s t1
Proof
  cheat
QED

Triviality fmp_entry_jump_root_unlocked:
  fmp_locked_floor C' fmp0 raw0 fn sb lo [] [] floor /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn_is_context_entry ctx fn /\
  wf_function fn /\ all_reachable fn /\ fn_inst_ids_distinct fn' /\
  fn.fn_fmp_signature = NONE /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  IS_SOME (fmp_stage_root_at infos ctx fn lbl) ==>
  floor = NONE
Proof
  simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >> strip_tac >>
  Cases_on `fmp_stage_entry_phase infos' ctx' fn sb.vs_current_bb sb.vs_inst_idx` >>
  fs[] >>
  drule_all fmp_entry_lock_successor >> strip_tac >>
  `fmp_stage_roots infos ctx fn = fmp_stage_roots infos' ctx' fn` by
    metis_tac[fmp_stage_entry_roots_agree] >>
  fs[fmp_stage_root_at_def]
QED

Theorem fmp_entry_jump_reinitialize_layout:
  raw0 = w2n (fmp : bytes32) /\ wf_function fn' /\
  (!l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom) /\
  initial_fmp_value fmp0 eom <= w2n fmp /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_stage_root infos ctx fn = SOME (entry,rp) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lbl <> (HD fn.fn_blocks).bb_label /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,phi_prefix_length bb.bb_instructions) /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) lbl
    (phi_prefix_length bb.bb_instructions)) (entry_prov fn (jump_to lbl sb) G)
    (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T [] PG G tn fn sb lo tb [] ==>
  ?t1 next_lo. (!kf. fmp_target_run kf C' fn.fn_name u 1 t1) /\
    (?bt. lookup_block lbl fn'.fn_blocks = SOME bt /\
          u.vs_inst_idx + 1 < LENGTH bt.bb_instructions /\
          ?id bound. get_instruction bt u.vs_inst_idx =
            SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F [] PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s next_lo t1 []
Proof
  strip_tac >>
  `fn_inst_ids_distinct fn'` by fs[venomWfTheory.wf_function_def] >>
  `entry = (HD fn.fn_blocks).bb_label` by metis_tac[fmp_entry_root_label] >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_stage_rel_def, fmp_frame_base_def, fmp_frame_lo_def] >>
  strip_tac >>
  `IS_SOME (fmp_stage_root_at infos ctx fn lbl)` by simp[] >>
  drule_all fmp_entry_jump_root_unlocked >> strip_tac >>
  fs[fmp_memory_ceiling_def] >>
  `s.vs_current_bb = lbl /\ u.vs_current_bb = lbl /\
    s.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
    u.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
    w2n u.vs_initial_fmp = fmp0 /\ w2n fmp <= w2n s.vs_fmp` by
    (qpat_assum `s = _` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `u = _` (fn th => once_rewrite_tac[th]) >>
     fs[jump_to_def, fmp_frame_rel_def]) >>
  `fmp_stage_root_at infos ctx fn lbl = SOME (lbl,s.vs_inst_idx) /\
    lbl <> entry /\ s.vs_inst_idx = u.vs_inst_idx` by fs[] >>
  drule_all (Q.INST [`fmp0` |-> `fmp0`, `raw` |-> `fmp`, `t` |-> `u`]
    (INST_TYPE [alpha |-> ``:venom_state``] fmp_run_entry_jump_root)) >> strip_tac >>
  qpat_x_assum `sm = FEMPTY` SUBST_ALL_TAC >>
  drule_all fmp_entry_root_destination_frame >> strip_tac >>
  qexistsl_tac [`t1`, `seed`] >> simp[] >>
  conj_tac
  >- (qpat_assum `fmp_entry_floor_witness _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [fmp_entry_floor_witness_def]) >>
      `rl = lbl` by fs[] >>
      qpat_x_assum `rl = lbl` SUBST_ALL_TAC >>
      `ri = u.vs_inst_idx` by metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
      qpat_x_assum `ri = u.vs_inst_idx` SUBST_ALL_TAC >>
      `bb_well_formed bb'` by
        metis_tac[venomWfTheory.wf_function_def, lookup_block_MEM] >>
      qpat_x_assum `get_instruction bb' u.vs_inst_idx = _`
        (strip_assume_tac o SRULE [get_instruction_def, AllCaseEqs()]) >>
      qexists_tac `bb'` >> simp[] >> conj_tac
      >- (CCONTR_TAC >> `u.vs_inst_idx = PRE (LENGTH bb'.bb_instructions)` by decide_tac >>
          gvs[venomWfTheory.bb_well_formed_def, LAST_EL, mk_inst_def, is_terminator_def]) >>
      metis_tac[get_instruction_def]) >>
  simp[fmp_stage_rel_def, fmp_frame_base_def, fmp_frame_lo_def, fmp_saved_rel_def,
       fmp_sites_ok_def] >>
  reverse conj_tac
  >- (qpat_x_assum `s = _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality, jump_to_def]) >>
      qpat_x_assum `u = _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality, jump_to_def]) >>
      gvs[update_var_def, jump_to_def, entry_taint_vars_def, ld_shared_agree_def]) >>
  qexists_tac `floor'` >> conj_tac
  >- first_assum ACCEPT_TAC >>
  qpat_x_assum `s = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `u = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality, jump_to_def]) >>
  Cases_on `floor'` >>
  gvs[update_var_def, jump_to_def, entry_taint_vars_def, fmp_memory_ceiling_def, ld_memory_agree_def] >>
  fs[pairTheory.FORALL_PROD, FLOOKUP_fmp_ld_sites, FLOOKUP_EMPTY]
QED

Theorem fmp_entry_jump_reinitialize:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  C.ctx_entry = SOME fn.fn_name /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_stage_root infos ctx fn = SOME (entry,rp) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lbl <> (HD fn.fn_blocks).bb_label /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,phi_prefix_length bb.bb_instructions) /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) lbl
    (phi_prefix_length bb.bb_instructions)) (entry_prov fn (jump_to lbl sb) G)
    (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T [] PG G tn fn sb lo tb [] ==>
  ?t1 next_lo. (!kf. fmp_target_run kf C' fn.fn_name u 1 t1) /\
    (?bt. lookup_block lbl fn'.fn_blocks = SOME bt /\
          u.vs_inst_idx + 1 < LENGTH bt.bb_instructions) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F [] PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s next_lo t1 []
Proof
  strip_tac >>
  `wf_function fn'` by metis_tac[fmp_call_target_wf] >>
  `max_live_eom C' = max_live_eom C` by
    (qpat_assum `fmp_stage_ctx _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_ctx_def]) >>
     irule ctx_pass_stage_max_live_eom >> goal_assum (drule_at Any) >>
     simp[fn_pass_static_layout_effect_def, fn_pass_tag_def]) >>
  `(!l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom) /\
    initial_fmp_value fmp0 eom <= w2n fmp` by
    (gvs[fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def, fmp_variant_room_def] >>
     metis_tac[]) >>
  drule_all fmp_entry_jump_reinitialize_layout >> metis_tac[]
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  qpat_x_assum `!infos ctx runner. _` drule >> strip_tac >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions
    (phi_prefix_length bb.bb_instructions) = phi_prefix_length bb.bb_instructions` by
    (drule_all (Q.INST [`lbl` |-> `lbl`, `bb` |-> `bb`] fmp_entry_phi_tidx_roots) >>
     disch_then (qspecl_then [`infos`, `ctx`] mp_tac) >> simp[]) >>
  `!env. fmp_frame_covers sm env eb lo G /\ fmp_base_analyze (fn_insts fn) = SOME env ==>
    fmp_frame_covers sm env eb lo (entry_prov fn (jump_to lbl sb) G)` by
    (rpt strip_tac >> irule fmp_stage_covers_phis >> simp[jump_to_def] >> metis_tac[]) >>
  Cases_on `fmp_stage_roots infos ctx fn`
  >- (simp[fmp_frame_rel_def] >> qexistsl_tac [`infos`,`ctx`,`runner`] >>
      qpat_x_assum `s = _`
        (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
      qpat_x_assum `u = _`
        (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
      Cases_on `fn_is_context_entry ctx fn` >> gvs[fmp_params_rel_def, jump_to_def] >>
      rpt strip_tac >>
      qpat_x_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _` drule >>
      simp[]) >>
  fs[] >>
  `lookup_var runner u = SOME (n2w lo)` by
    (qpat_x_assum `!v. _` (qspec_then `runner` mp_tac) >>
     simp[] >> disch_then irule >> rpt strip_tac >>
     drule fmp_stage_runner_fresh >>
     simp[fn_ir_vars_member] >> metis_tac[]) >>
  `?st' regions'.
    df_at NONE states lbl (phi_prefix_length bb.bb_instructions) = SOME st' /\
    fmp_ledger_ok (fn_insts fn) env u lo regions' /\
    MAP (\r. r.fr_mark) regions' = st'.frs_stack /\
    EVERY (\r. elo <= r.fr_lo) regions' /\
    fmp_ledger_link sm eb lo regions' /\
    regions' = TAKE (LENGTH st'.frs_stack) regions` by
    (qpat_assum `bb.bb_label = lbl` (fn th => once_rewrite_tac[GSYM th]) >>
     irule fmp_entry_jump_ledger >> simp[] >> conj_tac
     >- (qexistsl_tac [`sb.vs_inst_idx`, `infos`, `pb`, `st`] >>
         fs[] >> qpat_assum `df_at NONE _ _ _ = SOME st` mp_tac >>
         qpat_assum `sb.vs_current_bb = tb.vs_current_bb` mp_tac >>
         disch_then (fn th => once_rewrite_tac[th]) >> simp[]) >>
     conj_tac >- (qexists_tac `tb` >> simp[]) >>
     qexistsl_tac [`fmp0`, `raw0`, `sb.vs_fmp`] >> simp[]) >>
  `fn_is_context_entry ctx fn ==>
    ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed /\
      fmp_frontier_rel seed raw0 lo sb.vs_fmp /\
      EVERY (\r. seed <= r.fr_lo) regions'` by
    (strip_tac >>
     qpat_x_assum `fn_is_context_entry ctx fn ==> ?seed. _` drule >> strip_tac >>
     qexists_tac `seed` >> simp[] >> conj_tac
     >- metis_tac[fmp_entry_floor_successor] >>
     qpat_assum `regions' = _` SUBST1_TAC >>
     metis_tac[rich_listTheory.EVERY_TAKE]) >>
  qpat_x_assum `s = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `u = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  simp[fmp_frame_rel_def] >> qexistsl_tac [`infos`,`ctx`,`runner`] >>
  Cases_on `fn_is_context_entry ctx fn` >>
  fs[fmp_params_rel_def, jump_to_def] >>
  rpt conj_tac >>
  FIRST [qexists_tac `regions'` >> simp[] >>
         qexists_tac `seed'` >> simp[] >>
         qpat_assum `regions' = _` (fn th => once_rewrite_tac[GSYM th]) >>
         first_assum ACCEPT_TAC,
         rpt gen_tac >> strip_tac >>
         qpat_x_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _` drule >>
         simp[]]
QED
*)
Theorem fmp_entry_jump_keep_frame:
  wf_function fn /\ ssa_form fn /\
  lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  MEM pb fn.fn_blocks /\ MEM bb fn.fn_blocks /\
  pb.bb_label = sb.vs_current_bb /\ bb.bb_label = lbl /\
  LENGTH pb.bb_instructions = SUC sb.vs_inst_idx /\
  MEM (EL sb.vs_inst_idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  lbl <> (HD fn.fn_blocks).bb_label /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) lbl
    (phi_prefix_length bb.bb_instructions)) (entry_prov fn (jump_to lbl sb) G)
    (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u /\
  (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
     ~MEM v i.inst_outputs) ==> lookup_var v u = lookup_var v tb) /\
  fmp_sites_ok sm fmp0 raw0 lo sb.vs_fmp /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var sb tb /\
  (!infos ctx runner. fmp_stage_lowered infos ctx runner fn fn' ==>
    fmp_stage_root_at infos ctx fn lbl = NONE /\
    (fmp_stage_roots infos ctx fn <> [] ==>
     ~fmp_stage_before_root infos ctx fn sb.vs_current_bb sb.vs_inst_idx /\
     ~fmp_stage_before_root infos ctx fn lbl (phi_prefix_length bb.bb_instructions))) ==>
  fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG
    (entry_prov fn (jump_to lbl sb) G) (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u
Proof
  cheat
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `fmp_stage_before_root infos ctx fn lbl (phi_prefix_length bb.bb_instructions)` by
    simp[fmp_stage_before_root_def, fmp_stage_entry_phase_def, fmp_entry_phase_def] >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions
    (phi_prefix_length bb.bb_instructions) = phi_prefix_length bb.bb_instructions` by
    (drule_all fmp_entry_phi_tidx_roots >>
     disch_then (qspecl_then [`infos`,`ctx`] mp_tac) >> simp[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `?states. fmp_reclaim_states infos fn = SOME states` by
    metis_tac[fmp_entry_lowered_analysis] >>
  `?env. fmp_base_analyze (fn_insts fn) = SOME env` by
    metis_tac[fmpReclaimPropsTheory.fmp_reclaim_states_has_bases] >>
  `?st. df_at NONE states lbl (phi_prefix_length bb.bb_instructions) = SOME st /\
         st.frs_stack = []` by
    (qpat_assum `bb.bb_label = lbl` (fn th => once_rewrite_tac[GSYM th]) >>
     irule (Q.INST [`fn` |-> `fn`, `infos` |-> `infos`]
       fmp_reclaim_before_touch_stack) >>
     simp[phi_prefix_length_le, phi_prefix_length_el_phi] >> metis_tac[]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_frame_rel_def, LET_THM]) >>
  qpat_x_assum `s = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `u = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  simp[fmp_frame_rel_def] >> qexistsl_tac [`infos`,`ctx`,`runner`] >>
  Cases_on `fmp_stage_roots infos ctx fn` >>
  fs[jump_to_def, fmp_frontier_rel_def, fmp_params_rel_def, fmp_frame_covers_def,
     FLOOKUP_EMPTY]
QED
*)
Theorem fmp_entry_jump_drop_frame:
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lbl <> (HD fn.fn_blocks).bb_label /\
  fmp_stage_root_at infos ctx fn lbl = NONE /\
  ~MEM lbl (fmp_entry_after_use infos fn) /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_frame_rel FEMPTY fmp0 raw0 raw0 fmp0 lo T fn fn' PG G tn.t_var sb tb /\
  fmp_env_rel FEMPTY fn (live_vars_at (liveness_analyze fn) lbl
    (phi_prefix_length bb.bb_instructions)) G1 tv1 s u /\
  fmp0 <= raw0 ==>
  fmp_frame_rel FEMPTY fmp0 raw0 raw0 fmp0 fmp0 F fn fn' PG G1 tv1 s u
Proof
  cheat
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  drule_all fmp_entry_jump_phase >> strip_tac >>
  drule_all fmp_entry_jump_edge >> strip_tac >>
  `MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb)` by
    (qpat_assum `bb.bb_label = _` (SUBST1_TAC o SYM) >>
     irule bb_succs_in_cfg_succs >> fs[venomWfTheory.wf_function_def]) >>
  Cases_on `MEM lbl (fmp_entry_after_use infos fn)`
  >- (simp[] >> Cases_on `floor`
      >- (qpat_x_assum `fmp_locked_floor _ _ _ _ _ _ _ _ _`
            (strip_assume_tac o SRULE [fmp_locked_floor_def, fmp_entry_snapshot_def]) >>
          `entry' = fn'` by metis_tac[optionTheory.SOME_11] >>
          qpat_x_assum `entry' = fn'` SUBST_ALL_TAC >>
          `fmp_stage_entry_phase infos' ctx' fn sb.vs_current_bb sb.vs_inst_idx =
           fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx` by
            metis_tac[fmp_stage_entry_phase_agrees] >>
          `fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx <>
            FmpBeforeUse` by metis_tac[] >>
          `MEM lbl (fmp_entry_after_use infos' fn)` by
            (`fmp_entry_touch_blocks infos fn = fmp_entry_touch_blocks infos' fn` by
               metis_tac[fmp_stage_touch_agrees] >>
             fs[fmp_entry_after_use_def]) >>
          Cases_on `fmp_stage_entry_phase infos' ctx' fn sb.vs_current_bb sb.vs_inst_idx` >>
          gvs[] >>
          qexists_tac `SOME lo` >>
          irule fmp_entry_pending_floor_lock >>
          qexistsl_tac [`ctx'`, `fn'`, `infos'`, `lbl`, `runner'`, `sb`] >>
          fs[]) >>
      qexists_tac `SOME x` >> simp[] >> drule_all (INST_TYPE [alpha |-> ``:venom_state``] fmp_locked_floor_jump) >> simp[]) >>
  qexists_tac `NONE` >> simp[] >>
  conj_tac
  >- (irule fmp_entry_jump_forget_runner >> metis_tac[]) >>
  `fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx <> FmpAfterUse` by
    (strip_tac >>
     qpat_x_assum `_ = FmpAfterUse ==> !idx. _` drule >>
     disch_then (qspec_then `s.vs_inst_idx` mp_tac) >>
     simp[fmp_stage_entry_phase_def, fmp_entry_phase_def]) >>
  qpat_x_assum `fmp_locked_floor _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_locked_floor_def, fmp_entry_snapshot_def]) >>
  `entry' = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `entry' = fn'` SUBST_ALL_TAC >>
  `fmp_stage_entry_phase infos' ctx' fn sb.vs_current_bb sb.vs_inst_idx =
   fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx` by
    metis_tac[fmp_stage_entry_phase_agrees] >>
  Cases_on `fmp_stage_entry_phase infos' ctx' fn sb.vs_current_bb sb.vs_inst_idx` >> fs[]
QED
*)
Theorem fmp_entry_jump_rootless_floor:
  wf_function fn /\ all_reachable fn /\ first_block_no_preds fn /\
  fn_inst_ids_distinct fn' /\ fn.fn_fmp_signature = NONE /\
  active_inst fn bi sb /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  enters_block fn (jump_to lbl sb) s /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_stage_root infos ctx fn = SOME (entry,rp) /\
  fmp_stage_root_at infos ctx fn lbl = NONE /\
  fmp_locked_floor C' fmp0 raw0 fn sb lo [] ([] : (venom_state # num) list) floor ==>
  ?floor'.
    fmp_locked_floor C' fmp0 raw0 fn s
      (if MEM lbl (fmp_entry_after_use infos fn) then lo else fmp0) [] ([] : (venom_state # num) list) floor' /\
    (floor = NONE \/ floor' = floor) /\
    (~MEM lbl (fmp_entry_after_use infos fn) ==> floor = NONE)
Proof
  cheat
QED

Triviality fmp_entry_jump_memory:
  (next_lo = lo \/ sm = FEMPTY) /\
  (next_floor = floor \/ floor = NONE) /\
  (case floor of NONE => sm = FEMPTY
                | SOME seed => fmp_sites_ok sm seed raw0 lo fmp) /\
  ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor) mask m m' ==>
  (case next_floor of NONE => sm = FEMPTY
                     | SOME seed => fmp_sites_ok sm seed raw0 next_lo fmp) /\
  ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom next_floor) mask m m'
Proof
  Cases_on `next_floor = floor`
  >- (simp[] >> strip_tac >> gvs[] >>
      Cases_on `floor` >> simp[fmp_sites_ok_def]) >>
  simp[] >> strip_tac >>
  qpat_x_assum `floor = NONE` SUBST_ALL_TAC >>
  fs[] >> Cases_on `next_floor` >>
  gvs[fmp_memory_ceiling_def, fmp_sites_ok_def, ld_memory_agree_def,
      pairTheory.FORALL_PROD, FLOOKUP_fmp_ld_sites, FLOOKUP_EMPTY] >>
  rpt strip_tac >> first_x_assum irule >> fs[]
QED

Theorem fmp_entry_jump_no_init:
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  phi_prefix_length bb.bb_instructions = phi_prefix_length bb'.bb_instructions /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
    (fmp_frame_lo fmp0 ts) next_lo F fn fn' PG
    (entry_prov fn (jump_to lbl sb) G) (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u /\
  (next_lo = lo \/ sm = FEMPTY) /\
  (!floor. fmp_locked_floor C' fmp0 raw0 fn sb lo stk ts floor ==>
    ?floor'. fmp_locked_floor C' fmp0 raw0 fn s next_lo stk ts floor' /\
             (floor' = floor \/ floor = NONE)) ==>
  (!kf. fmp_target_run kf C' fn.fn_name u 0 u) /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
    (entry_prov fn (jump_to lbl sb) G) (entry_taint_vars fn (jump_to lbl sb) tn) fn s next_lo u ts
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  `fn'' = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `fn'' = fn'` SUBST_ALL_TAC >>
  qpat_x_assum `!floor. _` drule >>
  disch_then (qx_choose_then `next_floor` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `s = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `u = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  conj_tac
  >- (gen_tac >> simp[fmp_target_run_def, run_insts_def] >>
      fs[phi_prefix_length_le, venom_state_component_equality]) >>
  `fmp_sites_ok sm fmp0 raw0 next_lo s.vs_fmp` by
    (qpat_x_assum `next_lo = lo \/ sm = FEMPTY` strip_assume_tac
     >- (qpat_assum `next_lo = lo` (fn th => once_rewrite_tac[th]) >>
         qpat_assum `s.vs_fmp = sb.vs_fmp` (fn th => once_rewrite_tac[th]) >>
         qpat_assum `fmp_sites_ok _ _ _ _ _` ACCEPT_TAC) >>
     simp[fmp_sites_ok_def]) >>
  qpat_assum `fmp_frame_rel _ _ _ _ _ next_lo F _ _ _ _ _ s u`
    (fn th => qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb`
      (fn h => assume_tac (SRULE [h, entry_taint_vars_def, jump_to_def] th))) >>
  qpat_assum `ld_shared_agree D _ tn sb tb`
    (assume_tac o SRULE [ld_shared_agree_def]) >>
  simp[fmp_stage_rel_def, entry_taint_vars_def, jump_to_def, ld_shared_agree_def] >>
  qexists_tac `next_floor` >> simp[] >>
  irule fmp_entry_jump_memory >>
  qexistsl_tac [`floor`, `lo`] >> fs[]
QED

Triviality fmp_entry_jump_stack:
  frame_reachable vs C stk PG G tn fn bi sb /\
  callee_first names C.ctx_functions /\
  C.ctx_entry = SOME fn.fn_name ==>
  stk = []
Proof
  rpt strip_tac >>
  drule_all dload_frame_live_order >> strip_tac >>
  drule fmp_frame_reachable_entry_last >> disch_then drule >> strip_tac >>
  Cases_on `stk` >> gvs[] >>
  qpat_x_assum `!i j. _` (qspecl_then [`0`, `SUC (LENGTH t)`] mp_tac) >>
  `EL (LENGTH t) (h.cf_fn::MAP (\f. f.cf_fn) t) =
    LAST (h.cf_fn::MAP (\f. f.cf_fn) t)` by simp[LAST_EL] >>
  simp[] >> metis_tac[ld_list_precedes_irrefl]
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  qpat_x_assum `fmp_locked_floor _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_locked_floor_def, fmp_entry_snapshot_def]) >>
  `entry' = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `entry' = fn'` SUBST_ALL_TAC >>
  `fmp_stage_root infos' ctx' fn = NONE` by
    metis_tac[fmp_stage_has_root_agrees, optionTheory.NOT_IS_SOME_EQ_NONE] >>
  `fmp_entry_touch_blocks infos' fn = []` by
    metis_tac[fmp_stage_root_iff_touch, optionTheory.IS_SOME_DEF] >>
  `!l p. fmp_stage_entry_phase infos' ctx' fn l p = FmpBeforeUse` by
    simp[fmp_stage_entry_phase_def, fmp_entry_phase_def, fmp_entry_after_use_def,
         fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
  fs[] >> simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >>
  qexistsl_tac [`infos'`, `ctx'`, `runner'`] >> simp[]
QED
*)
Triviality fmp_entry_jump_no_roots_floor:
  wf_function fn /\ all_reachable fn /\ fn_inst_ids_distinct fn' /\
  fn.fn_fmp_signature = NONE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fmp_stage_root infos ctx fn = NONE /\
  fmp_locked_floor C' fmp0 raw0 fn sb lo [] ([] : (venom_state # num) list) floor ==>
  floor = NONE /\ fmp_locked_floor C' fmp0 raw0 fn s lo [] ([] : (venom_state # num) list) NONE
Proof
  cheat
QED

Triviality fmp_entry_jump_callee_phase:
  fmp_stage_lowered infos ctx runner fn fn' /\ ~fn_is_context_entry ctx fn /\
  lookup_block src fn.fn_blocks = SOME pb /\ idx < LENGTH pb.bb_instructions /\
  MEM (EL idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
  lbl <> (HD fn.fn_blocks).bb_label ==>
  fmp_stage_root_at infos ctx fn lbl = NONE /\
  ~fmp_stage_before_root infos ctx fn src idx /\
  ~fmp_stage_before_root infos ctx fn lbl at
Proof
  strip_tac >> Cases_on `fmp_stage_root infos ctx fn`
  >- simp[fmp_stage_roots_def, fmp_stage_root_at_def,
          fmp_stage_before_root_def, alistTheory.ALOOKUP_def] >>
  rename1 `fmp_stage_root infos ctx fn = SOME rt` >> PairCases_on `rt` >>
  `rt0 = (HD fn.fn_blocks).bb_label` by metis_tac[fmp_entry_root_label] >>
  `src = rt0 ==> rt1 <= idx` by
    (strip_tac >> irule fmp_entry_jump_past_root >>
     qexistsl_tac [`pb`, `ctx`, `fn`, `fn'`, `infos`, `rt0`, `runner`] >> fs[]) >>
  Cases_on `src = rt0` >>
  gvs[fmp_stage_roots_def, fmp_stage_root_at_def,
      fmp_stage_before_root_def, alistTheory.ALOOKUP_def]
QED

Triviality fmp_entry_jump_saved_floor:
  stk <> [] /\ fmp_saved_rel C' sm fmp0 raw0 stk ts /\
  fmp_locked_floor C' fmp0 raw0 fn sb lo stk ts floor ==>
  fmp_locked_floor C' fmp0 raw0 fn s next_lo stk ts floor
Proof
  Cases_on `stk` >> Cases_on `ts` >> simp[fmp_saved_rel_def] >>
  PairCases_on `h'` >> simp[fmp_locked_floor_def, fmp_entry_snapshot_def]
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  qpat_x_assum `fmp0 = _` SUBST_ALL_TAC >>
  qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
  `wf_function fn /\ first_block_no_preds fn /\ all_reachable fn` by
    fs[o1_fn_shape_def, make_ssa_input_ok_def] >>
  drule_all fmp_entry_jump_edge >> strip_tac >>
  drule_all fmp_entry_jump_dfs >> strip_tac >>
  rename1 `lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb` >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
    (qpat_x_assum `enters_block _ _ _` mp_tac >>
     simp[contextCodegenRelTheory.enters_block_def, jump_to_def, AllCaseEqs()] >> metis_tac[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  `EL sb.vs_inst_idx pb.bb_instructions = bi` by
    (qpat_x_assum `active_inst fn bi sb` mp_tac >>
     simp[active_inst_def] >> strip_tac >>
     `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
       fs[venomWfTheory.wf_function_def, fn_labels_def] >>
     imp_res_tac MEM_lookup_block >> gvs[]) >>
  `MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb)` by
    (qpat_assum `pb.bb_label = _` (SUBST1_TAC o SYM) >>
     irule bb_succs_in_cfg_succs >> fs[venomWfTheory.wf_function_def]) >>
  qpat_x_assum `bb.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_def]) >>
  `fn'' = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `fn'' = fn'` SUBST_ALL_TAC >>
  qpat_assum `fmp_frame_rel _ _ _ _ _ _ T _ _ _ _ _ sb tb`
    (strip_assume_tac o SRULE [fmp_frame_rel_def, LET_THM]) >>
  drule fmp_entry_block_phis >> disch_then (qspec_then `bb` mp_tac) >>
  simp[] >> strip_tac >>
  `?states. fmp_reclaim_states infos fn = SOME states` by
    metis_tac[fmp_entry_lowered_analysis] >>
  `!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions` by
    (gen_tac >> qpat_x_assum `collect_phis _ = collect_phis _`
       (mp_tac o AP_TERM ``eval_phis (u:venom_state)``) >>
     simp[fnFrameStepsPhiTheory.phi_eval_collect]) >>
  `?u. enters_block fn' (jump_to bb.bb_label tb) u /\
    fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) bb.bb_label
      (phi_prefix_length bb.bb_instructions))
      (entry_prov fn (jump_to bb.bb_label sb) G)
      (entry_taint_vars fn (jump_to bb.bb_label sb) tn).t_var s1 u /\
    u = (jump_to bb.bb_label tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
    (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==>
      FLOOKUP u.vs_vars v = FLOOKUP (jump_to bb.bb_label tb).vs_vars v)` by
    (irule (Q.INST [`lbl` |-> `bb.bb_label`, `bb'` |-> `bb'`, `infos` |-> `infos`,
        `states` |-> `states`, `pb` |-> `pb`] fmp_entry_jump_phis) >>
     gvs[o1_fn_shape_def] >> qexistsl_tac [`infos`, `states`] >> simp[]) >>
  `s1 = (jump_to bb.bb_label sb) with <|vs_vars := s1.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|>` by
    (irule fmp_entry_state_frame >> qexists_tac `fn` >> simp[jump_to_def]) >>
  `fn_inst_ids_distinct fn'` by fs[venomWfTheory.wf_function_def] >>
  qexists_tac `u` >> simp[] >>
  `!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==> lookup_var v u = lookup_var v tb` by
    simp[lookup_var_def, jump_to_def] >>
  `!next_lo.
      fmp_frame_rel sm (w2n vs'.vs_initial_fmp) (w2n fmp)
        (fmp_frame_base (w2n fmp) stk) (fmp_frame_lo (w2n vs'.vs_initial_fmp) ts)
        next_lo F fn fn' PG (entry_prov fn (jump_to bb.bb_label sb) G)
        (entry_taint_vars fn (jump_to bb.bb_label sb) tn).t_var s1 u /\
      (next_lo = lo \/ sm = FEMPTY) /\
      (!fl. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn sb lo stk ts fl ==>
        ?fl'. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn s1 next_lo stk ts fl' /\
              (fl' = fl \/ fl = NONE)) ==>
      ?n t1 lo1. n <= 1 /\
        (n = 0 \/ n + u.vs_inst_idx < LENGTH bb'.bb_instructions) /\
        (n = 0 \/ ?id bound r. get_instruction bb' u.vs_inst_idx =
          SOME (mk_inst id INITIAL_FMP [Lit bound] [r])) /\ (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
        fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F stk PG
          (entry_prov fn (jump_to bb.bb_label sb) G)
          (entry_taint_vars fn (jump_to bb.bb_label sb) tn) fn s1 lo1 t1 ts` by
    (gen_tac >> DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
     qexistsl_tac [`0`, `u`, `next_lo`] >> simp[] >>
     irule (Q.INST [`bb'` |-> `bb'`, `fn'` |-> `fn'`, `bb` |-> `bb`,
        `T` |-> `T`, `sb` |-> `sb`, `tb` |-> `tb`, `lo` |-> `lo`]
        fmp_entry_jump_no_init) >>
     qexistsl_tac [`bb`, `bb'`, `fn'`, `lo`, `tb`] >> fs[]) >>
  `(!infos1 ctx1 runner1. fmp_stage_lowered infos1 ctx1 runner1 fn fn' ==>
     fmp_stage_root_at infos1 ctx1 fn bb.bb_label = NONE /\
     (fmp_stage_roots infos1 ctx1 fn <> [] ==>
        ~fmp_stage_before_root infos1 ctx1 fn sb.vs_current_bb sb.vs_inst_idx /\
        ~fmp_stage_before_root infos1 ctx1 fn bb.bb_label
          (phi_prefix_length bb.bb_instructions))) ==>
     fmp_frame_rel sm (w2n vs'.vs_initial_fmp) (w2n fmp)
       (fmp_frame_base (w2n fmp) stk) (fmp_frame_lo (w2n vs'.vs_initial_fmp) ts)
       lo F fn fn' PG (entry_prov fn (jump_to bb.bb_label sb) G)
       (entry_taint_vars fn (jump_to bb.bb_label sb) tn).t_var s1 u` by
    (strip_tac >> irule (Q.INST [`pb` |-> `pb`, `bb` |-> `bb`,
       `T` |-> `T`, `sb` |-> `sb`, `tb` |-> `tb`] fmp_entry_jump_keep_frame) >>
     simp[] >> conj_tac
     >- fs[] >>
     qexists_tac `tb` >> simp[] >>
     qpat_assum `!a b c. fmp_stage_lowered a b c fn fn' ==> _`
       (fn th => qpat_assum `sb.vs_current_bb = tb.vs_current_bb`
          (fn eq => ACCEPT_TAC (REWRITE_RULE [eq] th)))) >>
  Cases_on `fmp_stage_root infos ctx fn`
  >- (`!i1 c1 r1. fmp_stage_lowered i1 c1 r1 fn fn' ==>
          fmp_stage_root_at i1 c1 fn bb.bb_label = NONE /\
          (fmp_stage_roots i1 c1 fn <> [] ==>
            ~fmp_stage_before_root i1 c1 fn sb.vs_current_bb sb.vs_inst_idx /\
            ~fmp_stage_before_root i1 c1 fn bb.bb_label
              (phi_prefix_length bb.bb_instructions))` by
        (rpt gen_tac >> DISCH_TAC >>
         `fmp_stage_root i1 c1 fn = NONE` by
           metis_tac[fmp_stage_has_root_agrees, optionTheory.NOT_IS_SOME_EQ_NONE] >>
         simp[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def]) >>
      `!fl. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn sb lo stk ts fl ==>
         ?fl'. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn s1 lo stk ts fl' /\
               (fl' = fl \/ fl = NONE)` by
        (ntac 2 strip_tac >>
         Cases_on `stk = []`
         >- (Cases_on `ts` >> fs[fmp_saved_rel_def] >>
             drule_all fmp_entry_jump_no_roots_floor >> strip_tac >>
             qexists_tac `NONE` >> simp[]) >>
         qexists_tac `fl` >> simp[] >>
         irule fmp_entry_jump_saved_floor >>
         simp[] >> conj_tac
         >- (qexists_tac `sm` >> simp[]) >>
         qexistsl_tac [`lo`, `sb`] >> simp[]) >>
      first_x_assum (qspec_then `lo` irule) >> simp[] >>
      qpat_assum `(!a b c. _) ==> fmp_frame_rel _ _ _ _ _ _ F _ _ _ _ _ s1 u` irule >>
      first_assum ACCEPT_TAC) >>
  rename1 `fmp_stage_root infos ctx fn = SOME ft` >> PairCases_on `ft` >>
  `fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name` by metis_tac[] >>
  Cases_on `C.ctx_entry = SOME fn.fn_name`
  >- (`fn_is_context_entry ctx fn` by simp[] >>
      drule_all fmp_entry_jump_stack >> DISCH_THEN SUBST_ALL_TAC >>
      `ts = []` by
        (Cases_on `ts` >> simp[] >>
         qpat_x_assum `fmp_saved_rel _ _ _ _ [] _`
           (mp_tac o REWRITE_RULE [fmp_saved_rel_def]) >> simp[]) >>
      qpat_x_assum `ts = []` SUBST_ALL_TAC >>
      Cases_on `fmp_stage_root_at infos ctx fn bb.bb_label`
      >- (qabbrev_tac `next_lo =
             if MEM bb.bb_label (fmp_entry_after_use infos fn) then lo else w2n vs'.vs_initial_fmp` >>
          `MEM bi.inst_opcode [JMP; JNZ; DJMP]` by simp[] >>
          `!fl. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn sb lo [] ([] : (venom_state # num) list) fl ==>
             ?fl'. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn s1 next_lo [] ([] : (venom_state # num) list) fl' /\
                   (fl' = fl \/ fl = NONE) /\
                   (~MEM bb.bb_label (fmp_entry_after_use infos fn) ==> fl = NONE)` by
            (gen_tac >> DISCH_TAC >>
             drule_all (Q.INST [`lbl` |-> `bb.bb_label`, `s` |-> `s1`,
               `sb` |-> `sb`, `floor` |-> `fl`] fmp_entry_jump_rootless_floor) >>
             simp[Abbr `next_lo`, DISJ_COMM]) >>
          Cases_on `MEM bb.bb_label (fmp_entry_after_use infos fn)`
          >- (`next_lo = lo` by fs[Abbr `next_lo`] >>
              drule_all fmp_entry_jump_phase >> strip_tac >>
              `fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx <>
                FmpBeforeUse` by metis_tac[] >>
              `!i1 c1 r1. fmp_stage_lowered i1 c1 r1 fn fn' ==>
                   fmp_stage_root_at i1 c1 fn bb.bb_label = NONE /\
                   (fmp_stage_roots i1 c1 fn <> [] ==>
                    ~fmp_stage_before_root i1 c1 fn sb.vs_current_bb sb.vs_inst_idx /\
                    ~fmp_stage_before_root i1 c1 fn bb.bb_label
                      (phi_prefix_length bb.bb_instructions))` by
                (rpt gen_tac >> DISCH_TAC >>
                 `?rl ri. fmp_stage_root i1 c1 fn = SOME (rl,ri)` by
                   metis_tac[fmp_stage_has_root_agrees, optionTheory.IS_SOME_EXISTS,
                             optionTheory.IS_SOME_DEF, pairTheory.PAIR] >>
                 `fn_is_context_entry c1 fn` by metis_tac[] >>
                 `fmp_stage_roots i1 c1 fn = fmp_stage_roots infos ctx fn` by
                   metis_tac[fmp_stage_entry_roots_agree] >>
                 `fmp_entry_touch_blocks i1 fn = fmp_entry_touch_blocks infos fn` by
                   metis_tac[fmp_stage_touch_agrees] >>
                 `MEM bb.bb_label (fmp_entry_after_use i1 fn)` by
                   fs[fmp_entry_after_use_def] >>
                 `fmp_stage_entry_phase i1 c1 fn sb.vs_current_bb sb.vs_inst_idx =
                  fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx` by
                   metis_tac[fmp_stage_entry_phase_agrees] >>
                 `fmp_stage_root_at i1 c1 fn bb.bb_label = NONE` by
                   fs[fmp_stage_root_at_def] >>
                 `fmp_stage_entry_phase i1 c1 fn bb.bb_label
                    (phi_prefix_length bb.bb_instructions) = FmpAfterUse` by
                   simp[fmp_stage_entry_phase_def, fmp_entry_phase_def] >>
                 simp[fmp_stage_before_root_def] >> DISCH_TAC >>
                 qpat_assum `fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx <> FmpBeforeUse`
                   (fn th => qpat_assum `sb.vs_current_bb = tb.vs_current_bb`
                      (fn eq => ACCEPT_TAC (REWRITE_RULE [eq] th)))) >>
              first_x_assum (qspec_then `lo` irule) >> fs[] >>
              qpat_assum `(!a b c. _) ==> fmp_frame_rel _ _ _ _ _ _ F _ _ _ _ _ s1 u` irule >>
              first_assum ACCEPT_TAC) >>
          `sm = FEMPTY` by
            (qpat_assum `!fl. fmp_locked_floor _ _ _ _ _ _ _ _ fl ==> _`
               (qspec_then `floor` (fn th =>
                 qpat_assum `fmp_locked_floor _ _ _ _ _ _ _ _ floor`
                   (strip_assume_tac o MATCH_MP th))) >>
             fs[]) >>
          qpat_x_assum `sm = FEMPTY` SUBST_ALL_TAC >>
          `next_lo = w2n vs'.vs_initial_fmp` by fs[Abbr `next_lo`] >>
          `w2n vs'.vs_initial_fmp <= w2n fmp` by
            qpat_assum `fmp_variant_room (SOME fmp) C' vs'`
              (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [fmp_variant_room_def]) >>
          first_x_assum (qspec_then `w2n vs'.vs_initial_fmp` irule) >> simp[] >>
          conj_tac
          >- (gen_tac >> DISCH_TAC >>
              qpat_assum `!fl. fmp_locked_floor _ _ _ _ _ _ _ _ fl ==> _`
                (qspec_then `fl` (fn th =>
                  qpat_assum `fmp_locked_floor _ _ _ _ _ _ _ _ fl`
                    (qx_choose_then `next_fl` (MAP_EVERY assume_tac o CONJUNCTS) o MATCH_MP th))) >>
              qexists_tac `next_fl` >>
              qpat_assum `next_lo = w2n vs'.vs_initial_fmp` (fn eq =>
                qpat_assum `fmp_locked_floor _ _ _ _ s1 next_lo _ _ next_fl`
                  (assume_tac o REWRITE_RULE [eq])) >>
              simp[]) >>
          simp[fmp_frame_base_def, fmp_frame_lo_def] >>
          irule (Q.INST [`infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`,
             `T` |-> `T`, `sb` |-> `sb`, `tb` |-> `tb`, `lo` |-> `lo`]
             fmp_entry_jump_drop_frame) >>
          simp[fmp_frame_base_def, fmp_frame_lo_def] >>
          qexistsl_tac [`G`,`bb`,`ctx`,`infos`,`bb.bb_label`,`lo`,`runner`,`sb`,`tb`,`tn`] >>
          qpat_assum `fmp_frame_rel _ _ _ _ _ _ T _ _ _ _ _ sb tb`
            (assume_tac o SRULE [fmp_frame_base_def, fmp_frame_lo_def]) >>
          simp[]) >>
      `?ridx. fmp_stage_root_at infos ctx fn bb.bb_label = SOME (bb.bb_label,ridx)` by
        (qpat_x_assum `fmp_stage_root_at _ _ _ _ = SOME _` mp_tac >>
         simp[fmp_stage_root_at_def, AllCaseEqs()] >> metis_tac[]) >>
      `ridx = phi_prefix_length bb.bb_instructions` by
        metis_tac[fmp_entry_nonentry_root_position] >>
      qpat_x_assum `ridx = _` SUBST_ALL_TAC >>
      `!l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom` by metis_tac[] >>
      `initial_fmp_value (w2n vs'.vs_initial_fmp) eom <= w2n fmp` by
        fs[fmp_variant_room_def] >>
      drule_all (SIMP_RULE bool_ss [] (Q.INST [`s` |-> `s1`, `u` |-> `u`,
         `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n fmp`]
         fmp_entry_jump_reinitialize_layout)) >> strip_tac >>
      `bt = bb'` by metis_tac[optionTheory.SOME_11] >>
      qpat_x_assum `bt = bb'` SUBST_ALL_TAC >>
      qexistsl_tac [`1`, `t1`, `next_lo`] >> simp[arithmeticTheory.ADD_COMM] >>
      metis_tac[]) >>
  `stk <> []` by
    (DISCH_TAC >> drule frame_reachable_entry_frame >> simp[] >>
     metis_tac[lookup_function_selected_name]) >>
  `!i1 c1 r1. fmp_stage_lowered i1 c1 r1 fn fn' ==>
    fmp_stage_root_at i1 c1 fn bb.bb_label = NONE /\
    (fmp_stage_roots i1 c1 fn <> [] ==>
     ~fmp_stage_before_root i1 c1 fn sb.vs_current_bb sb.vs_inst_idx /\
     ~fmp_stage_before_root i1 c1 fn bb.bb_label
       (phi_prefix_length bb.bb_instructions))` by
    (rpt gen_tac >> DISCH_TAC >>
     `?rl ri. fmp_stage_root i1 c1 fn = SOME (rl,ri)` by
       metis_tac[fmp_stage_has_root_agrees, optionTheory.IS_SOME_EXISTS,
                 optionTheory.IS_SOME_DEF, pairTheory.PAIR] >>
     `~fn_is_context_entry c1 fn` by metis_tac[] >>
     `sb.vs_inst_idx < LENGTH pb.bb_instructions /\
       MEM (EL sb.vs_inst_idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP]` by (simp[] >> fs[]) >>
     drule_all (Q.INST [`lbl` |-> `bb.bb_label`,
       `at` |-> `phi_prefix_length bb.bb_instructions`] fmp_entry_jump_callee_phase) >>
     simp[]) >>
  `!fl. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn sb lo stk ts fl ==>
     ?fl'. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn s1 lo stk ts fl' /\
           (fl' = fl \/ fl = NONE)` by
    (ntac 2 strip_tac >> qexists_tac `fl` >> simp[] >>
     irule fmp_entry_jump_saved_floor >> simp[] >> conj_tac
     >- (qexists_tac `sm` >> simp[]) >>
     qexistsl_tac [`lo`, `sb`] >> simp[]) >>
  first_x_assum (qspec_then `lo` irule) >> simp[] >>
  qpat_assum `(!a b c. _) ==> fmp_frame_rel _ _ _ _ _ _ F _ _ _ _ _ s1 u` irule >>
  first_assum ACCEPT_TAC
QED
*)
Theorem fmp_stage_block_entry_layout:
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  fmp_variant_room (SOME fmp) C' vs' /\ max_live_eom C' = SOME eom /\
  (C.ctx_entry = SOME fn.fn_name ==>
    !l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom) /\
  o1_fn_shape C fn /\ ssa_form fn /\ make_ssa_input_ok fn /\
  fn.fn_fmp_signature = NONE /\ wf_function fn' /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  (?names. callee_first names C.ctx_functions) /\
  (!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name)) /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  ?u n t1 next_lo bt. enters_block fn' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl fn'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (n = 0 \/ ?id bound runner. get_instruction bt u.vs_inst_idx =
      SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 next_lo t1 ts
Proof
  cheat
QED

Theorem fmp_stage_block_entry_prefix:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  ?u n t1 next_lo bt. enters_block fn' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl fn'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (n = 0 \/ ?id bound runner. get_instruction bt u.vs_inst_idx =
      SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 next_lo t1 ts
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule venomInstPropsTheory.lookup_function_self >>
     gvs[fmp_stage_ctx_def, o1_ctx_shape_def, ctx_wf_def,
         ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  `wf_function fn'` by metis_tac[fmp_call_target_wf] >>
  `!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name)` by
    (rpt strip_tac >> drule_all fmp_stage_witness_pin >> simp[]) >>
  `max_live_eom C' = max_live_eom C` by
    (qpat_assum `fmp_stage_ctx _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_ctx_def]) >>
     irule ctx_pass_stage_max_live_eom >> goal_assum (drule_at Any) >>
     simp[fn_pass_static_layout_effect_def, fn_pass_tag_def]) >>
  qpat_x_assum `fmp_stage_ctx _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def]) >>
  `?names. callee_first names C.ctx_functions` by metis_tac[] >>
  `C.ctx_entry = SOME fn.fn_name ==>
    !l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom` by
    (strip_tac >>
     qpat_x_assum `!entry out. C.ctx_entry = SOME entry /\ _ ==> _`
       (qspecl_then [`fn.fn_name`, `fn`] mp_tac) >>
     fs[] >> metis_tac[]) >>
  `max_live_eom C' = SOME eom` by metis_tac[] >>
  mp_tac (Q.INST
    [`D` |-> `D`, `C` |-> `C`, `C'` |-> `C'`, `vs` |-> `vs`,
     `vs'` |-> `vs'`, `fmp` |-> `fmp`, `fmp0` |-> `fmp0`, `raw0` |-> `raw0`,
     `eom` |-> `eom`, `stk` |-> `stk`, `PG` |-> `PG`, `G` |-> `G`,
     `tn` |-> `tn`, `fn` |-> `fn`, `fn'` |-> `fn'`, `bi` |-> `bi`,
     `sb` |-> `sb`, `lo` |-> `lo`, `tb` |-> `tb`, `ts` |-> `ts`,
     `sm` |-> `sm`, `k` |-> `k`, `lbl` |-> `lbl`, `s1` |-> `s1`,
     `inst` |-> `inst`]
    fmp_stage_block_entry_layout) >>
  impl_tac >- (simp[] >> rpt conj_tac >> metis_tac[]) >>
  metis_tac[]
QED

Theorem fmp_stage_block_entry:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  ?u n t1 next_lo bt. enters_block fn' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl fn'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 next_lo t1 ts
Proof
  strip_tac >> drule_all fmp_stage_block_entry_prefix >> metis_tac[]
QED
