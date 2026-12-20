Theory loadElimHomogeneousCurrentness
Ancestors
  loadElimSingletonSuffix loadElimSingletonCurrentness loadElimSelectedGeneration loadElimNormalizedCuts
  loadElimActualGeneration loadElimSolverProvenance loadElimNonempty loadElimExitCurrentness
  loadElimTransferProvenance loadElimOccurrence loadElimDefs
  loadElimPopulation loadElimOccurrenceCoverage loadElimOperationalHistory analysisSimProofsBase
  loadElimLatestRead loadElimKeyRead loadElimKeyShapeInvariant loadElimConfiguredGeneration
  loadElimAbsoluteKey loadElimGenerationSound loadElimOccurrenceRead dfgCorrectnessProof venomExecProps words pred_set
  loadElimReachableSSA loadElimOperandValidity loadElimNormalizeHelpers
  loadElimCopyGraph loadElimReachedNormalize loadElimSingletonAvailability
  dfgDefs venomInst codegenReadyCompute arithmetic loadElimAssignSemantics
  dfAnalyzeDefs cfgDefs cfgAnalysisProps venomWf venomExecProofs venomInstProps venomState
  sccpCorrectnessProofs simplifyCfgPhiSemantics simplifyCfgPhiRepair
  simplifyCfgStruct finite_map list rich_list

Definition le_lattice_witness_def:
  le_lattice_witness ctx sites graph key gen per a h s g mid <=>
    ?pre bb n k u v.
      h = pre ++ g :: mid /\ g = StepOcc bb n k u v /\
      le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
      normalize_operand graph [] gen = per /\
      eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME (n2w a) /\
      a < dimword (:256) /\
      le_key_address_at (sites (pre ++ [g]) (le_occ_after g)) ctx.lctx_addr_space key
        (le_occ_after g) = SOME a /\
      le_key_address_at (sites h s) ctx.lctx_addr_space key s = SOME a /\
      EVERY (\q. !x. (per = Var x \/ key = LK_Op (Var x)) ==> x NOTIN le_occ_writes q) mid /\
      EVERY (le_occ_keeps ctx.lctx_addr_space a) mid
End

Theorem le_generator_value_at_address:
  le_configured_context ctx /\ le_transfer_generates ctx inst key gen /\
  eval_operand (HD inst.inst_operands) u = SOME (n2w a) /\
  a < dimword (:256) /\ step_inst k C inst u = OK v ==>
  ?w. le_read_address ctx.lctx_addr_space a v = SOME w /\ eval_operand gen v = SOME w
Proof
  strip_tac >> fs[le_transfer_generates_def]
  >- (drule_all le_configured_load_opcode >> strip_tac >>
      `eval_operand addr u = SOME (n2w a)` by
        (qpat_x_assum `eval_operand (HD _) _ = _` mp_tac >> asm_rewrite_tac[HD]) >>
      drule_all le_generating_load_state >> simp[w2n_n2w, LESS_MOD] >> strip_tac >>
      rename1 `v = update_var out value u` >> qexists_tac `value` >>
      simp[eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  drule_all le_configured_store_opcode >> strip_tac >>
  `eval_operand addr u = SOME (n2w a)` by
    (qpat_x_assum `eval_operand (HD _) _ = _` mp_tac >> asm_rewrite_tac[HD]) >>
  drule_all le_generating_store_state >> simp[w2n_n2w, LESS_MOD] >> strip_tac >>
  rename1 `eval_operand gen u = SOME w` >>
  qexists_tac `w` >> simp[] >>
  Cases_on `gen` >> fs[eval_operand_def, lookup_var_def]
QED

Theorem le_lattice_witness_value_at_cut:
  le_occ_prefix C fn s0 (h ++ ext) i s /\ obs = le_occ_after (LAST h) /\
  le_configured_context ctx /\ le_lattice_witness ctx sites dfg_empty key op op a h obs g mid ==>
  ?w. le_key_read_at (sites h obs) ctx.lctx_addr_space key obs = SOME w /\
      eval_operand op obs = SOME w
Proof
  strip_tac >> fs[le_lattice_witness_def] >>
  qpat_x_assum `g = _` SUBST_ALL_TAC >>
  qabbrev_tac `g = StepOcc bb n k u v` >>
  `le_occ_valid C fn g` by (irule le_occ_prefix_member >> simp[] >> metis_tac[MEM_APPEND, MEM]) >>
  `step_inst k C (EL n bb.bb_instructions) u = OK v` by
    fs[Abbr `g`, le_occ_valid_def] >>
  `?w. le_read_address ctx.lctx_addr_space a v = SOME w /\
      eval_operand op v = SOME w` by metis_tac[le_generator_value_at_address] >>
  `h = (pre ++ [g]) ++ mid` by simp[APPEND_ASSOC] >>
  `le_read_address ctx.lctx_addr_space a obs =
      le_read_address ctx.lctx_addr_space a (le_occ_after g)` by
    (mp_tac (Q.INST [`pre` |-> `pre ++ [g]`, `rest` |-> `mid`, `ext` |-> `ext`,
       `space` |-> `ctx.lctx_addr_space`, `a` |-> `a`]
       le_occ_keeps_read) >>
     simp[GSYM (ASSUME ``h = (pre ++ [g]) ++ mid``), LAST_APPEND_CONS] >>
     metis_tac[]) >>
  `le_occ_chain s0 h obs` by
    (`h <> []` by simp[] >>
     drule le_occ_prefix_chain >> PURE_ONCE_REWRITE_TAC[le_occ_chain_append] >> strip_tac >>
     metis_tac[le_occ_chain_end]) >>
  `le_occ_chain (le_occ_after g) mid obs /\ EVERY (le_occ_valid C fn) mid` by
    (conj_tac
     >- (qpat_x_assum `le_occ_chain s0 h obs` mp_tac >>
         qpat_assum `h = (pre ++ [g]) ++ mid`
           (fn th => PURE_REWRITE_TAC[th, GSYM APPEND_ASSOC, APPEND]) >>
         PURE_ONCE_REWRITE_TAC[le_occ_chain_append] >>
         PURE_REWRITE_TAC[le_occ_chain_def] >> metis_tac[]) >>
     drule le_occ_prefix_valid >> simp[]) >>
  `le_occ_post g = v` by simp[Abbr `g`, le_occ_post_def] >>
  `eval_operand op obs = eval_operand op v` by
    (namedCases_on `op` ["lit", "x", "label"]
     >- rewrite_tac[eval_operand_def]
     >- (pure_rewrite_tac[eval_operand_def] >>
         `EVERY (\q. x NOTIN le_occ_writes q) mid` by fs[EVERY_MEM] >>
         metis_tac[le_occ_chain_lookup, le_occ_after_lookup]) >>
     drule_all le_occ_chain_labels >>
     fs[Abbr `g`, le_occ_after_def, eval_operand_def, COND_RAND]) >>
  qexists_tac `w` >>
  gvs[le_key_read_at_def, le_read_address_occ_after]
QED

Theorem le_lattice_witness_value:
  le_occ_prefix C fn s0 h i s /\ le_configured_context ctx /\
  le_lattice_witness ctx sites dfg_empty key op op a h s g mid ==>
  ?w. le_key_read_at (sites h s) ctx.lctx_addr_space key s = SOME w /\
      eval_operand op s = SOME w
Proof
  strip_tac >>
  `h <> []` by fs[le_lattice_witness_def] >>
  `s = le_occ_after (LAST h)` by metis_tac[le_occ_chain_end, le_occ_prefix_chain] >>
  mp_tac (Q.INST [`ext` |-> `[]`, `obs` |-> `s`] le_lattice_witness_value_at_cut) >>
  simp[] >> metis_tac[]
QED

Theorem le_lattice_predecessor_witness_value:
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\ pre <> [] /\
  le_configured_context ctx /\ le_lattice_witness ctx sites dfg_empty key op op a pre u g mid ==>
  ?w. le_key_read_at (sites pre u) ctx.lctx_addr_space key u = SOME w /\
      eval_operand op u = SOME w
Proof
  strip_tac >>
  `le_occ_chain s0 pre u` by
    (drule le_occ_prefix_chain >> simp[le_occ_chain_append, le_occ_chain_def, le_occ_pre_def]) >>
  `u = le_occ_after (LAST pre)` by metis_tac[le_occ_chain_end] >>
  metis_tac[le_lattice_witness_value_at_cut]
QED

Theorem le_lattice_join_witness_value:
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\
  le_key_address_at (sites (pre ++ PhiOcc bb u p :: suffix) s) ctx.lctx_addr_space key s = SOME a /\
  le_key_address_at (sites pre u) ctx.lctx_addr_space key u = SOME a /\
  a < dimword (:256) /\ EVERY (le_occ_keeps ctx.lctx_addr_space a) (PhiOcc bb u p :: suffix) ==>
  le_key_read_at (sites pre u) ctx.lctx_addr_space key u =
    le_key_read_at (sites (pre ++ PhiOcc bb u p :: suffix) s) ctx.lctx_addr_space key s
Proof
  strip_tac >> drule_all le_occ_join_keeps_read >> simp[le_key_read_at_def]
QED

Definition le_homogeneous_retained_occ_def:
  (le_homogeneous_retained_occ ctx fn graph key r (StepOcc bb n fuel u t) <=>
    ?vs. vs <> [] /\ EVERY (\op. normalize_operand graph [] op = r) vs /\
    FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) bb.bb_label n)) key = SOME vs /\
    FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) bb.bb_label (SUC n))) key = SOME vs /\
    (!op. ~le_transfer_generates ctx (EL n bb.bb_instructions) key op)) /\
  (le_homogeneous_retained_occ ctx fn graph key r (PhiOcc bb u t) <=>
    ?vs. vs <> [] /\ EVERY (\op. normalize_operand graph [] op = r) vs /\
    FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) bb.bb_label 0)) key = SOME vs)
End

Definition le_retained_key_occ_def:
  (le_retained_key_occ ctx fn key accept (StepOcc bb n fuel u t) <=>
    ?vs. vs <> [] /\ EVERY accept vs /\
    FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) bb.bb_label n)) key = SOME vs /\
    FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) bb.bb_label (SUC n))) key = SOME vs /\
    (!op. ~le_transfer_generates ctx (EL n bb.bb_instructions) key op)) /\
  (le_retained_key_occ ctx fn key accept (PhiOcc bb u t) <=>
    ?vs. vs <> [] /\ EVERY accept vs /\
    FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) bb.bb_label 0)) key = SOME vs)
End

Theorem le_occ_retained_transfer:
  wf_function fn /\ fn_inst_wf fn /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 h i s /\ MEM (StepOcc bb n fuel u t) h /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_retained_key_occ ctx fn key accept (StepOcc bb n fuel u t) ==>
  inst_wf (EL n bb.bb_instructions) /\
  ?ops. FLOOKUP (unwrap_load_lattice (load_transfer ctx (EL n bb.bb_instructions)
    (df_at NONE (load_analyze ctx fn) bb.bb_label n))) key = SOME ops /\
    (!op. ops = [op] ==> ~le_transfer_generates ctx (EL n bb.bb_instructions) key op)
Proof
  strip_tac >>
  `le_occ_valid C fn (StepOcc bb n fuel u t)` by metis_tac[le_occ_prefix_member] >>
  drule_all le_occ_step_wf >> strip_tac >> simp[] >>
  drule_all le_occ_step_dfs >> strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb /\ n < LENGTH bb.bb_instructions` by
    (fs[le_occ_valid_def] >> metis_tac[lookup_block_label]) >>
  drule_all le_analyze_step_transfer >> strip_tac >>
  fs[le_retained_key_occ_def] >> metis_tac[]
QED

Theorem le_occ_singleton_retains_key:
  wf_function fn /\ fn_inst_wf fn /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 h i s /\ MEM e h /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_singleton_retained_occ ctx fn key op e ==>
  le_retained_key_occ ctx fn key (\_. T) e
Proof
  strip_tac >> namedCases_on `e` ["bb n fuel u t", "bb u t"]
  >- (drule_all le_occ_step_dfs >> strip_tac >>
      `le_occ_valid C fn (StepOcc bb n fuel u t)` by metis_tac[le_occ_prefix_member] >>
      `lookup_block bb.bb_label fn.fn_blocks = SOME bb /\ n < LENGTH bb.bb_instructions` by
        (fs[le_occ_valid_def] >> metis_tac[lookup_block_label]) >>
      drule_all le_analyze_step_transfer >> strip_tac >>
      fs[le_singleton_retained_occ_def, le_retained_key_occ_def] >>
      rpt strip_tac >>
      drule le_transfer_generates_lookup >>
      disch_then (qspec_then `df_at NONE (load_analyze ctx fn) bb.bb_label n`
        assume_tac) >>
      gvs[]) >>
  fs[le_singleton_retained_occ_def, le_retained_key_occ_def] >>
  qexists_tac `[op]` >> simp[]
QED

Theorem le_retained_key_occ_no_write:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_occ_prefix C fn s0 h i s /\ MEM e h /\
  le_retained_key_occ ctx fn (LK_Op (Var v)) accept e ==>
  v NOTIN le_occ_writes e
Proof
  strip_tac >> irule le_present_occ_key_no_write >>
  qexistsl [`C`, `ctx`, `h`, `fn`, `i`, `s`, `s0`] >>
  Cases_on `e` >> gvs[le_retained_key_occ_def] >> metis_tac[]
QED

Theorem le_retained_key_suffix_no_write:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_occ_prefix C fn s0 (pre ++ g :: mid) i s /\
  EVERY (le_retained_key_occ ctx fn key accept) mid ==>
  !v. key = LK_Op (Var v) ==> EVERY (\q. v NOTIN le_occ_writes q) mid
Proof
  strip_tac >> qx_gen_tac `v` >> strip_tac >>
  simp[EVERY_MEM] >> qx_gen_tac `q` >> strip_tac >>
  `le_retained_key_occ ctx fn (LK_Op (Var v)) accept q` by fs[EVERY_MEM] >>
  irule le_retained_key_occ_no_write >>
  qexistsl [`C`, `accept`, `ctx`, `fn`, `pre ++ g :: mid`, `i`, `s`, `s0`] >> simp[]
QED

Theorem le_analyze_list_step[local]:
  wf_function fn /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ n < LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) lbl (SUC n))) key = SOME vs ==>
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) lbl n)) key = SOME vs \/
  ?op. vs = [op] /\ le_transfer_generates ctx (EL n bb.bb_instructions) key op
Proof
  strip_tac >> drule_all le_analyze_step_transfer >> strip_tac >>
  gvs[] >> drule le_transfer_lookup_origin >> simp[]
QED

Theorem le_occ_prefix_generation_suffix:
  !C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
  !ctx key vs accept.
  wf_function fn /\ fn_inst_wf fn /\ le_configured_context ctx /\
  ctx.lctx_dfg = dfg_build_function fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME vs /\
  vs <> [] /\ EVERY accept vs ==>
  ?pre bb n fuel u t suffix op.
    es = pre ++ StepOcc bb n fuel u t :: suffix /\
    le_transfer_generates ctx (EL n bb.bb_instructions) key op /\
    accept op /\
    FLOOKUP (unwrap_load_lattice
      (df_at NONE (load_analyze ctx fn) bb.bb_label (SUC n))) key = SOME [op] /\
    EVERY (le_retained_key_occ ctx fn key accept) suffix
Proof
  ho_match_mp_tac le_occ_prefix_strongind >> rpt conj_tac
  >- suspend "start"
  >- suspend "next"
  >> suspend "block"
QED

Resume le_occ_prefix_generation_suffix[start]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `p.vs_current_bb = s0.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  `MEM s0.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[sccpProofsBaseTheory.entry_label_in_dfs_pre] >> gvs[] >>
  `unwrap_load_lattice (df_at NONE (load_analyze ctx fn) s0.vs_current_bb
     (phi_prefix_length bb.bb_instructions)) =
   unwrap_load_lattice (df_at NONE (load_analyze ctx fn) s0.vs_current_bb 0)` by
    (irule le_analyze_phi_prefix_lookup >> simp[]) >>
  `FLOOKUP (unwrap_load_lattice
     (df_at NONE (load_analyze ctx fn) s0.vs_current_bb 0)) key = NONE` by
    (irule le_analyze_entry_no_lookup >> simp[] >> metis_tac[]) >> gvs[]
QED

Resume le_occ_prefix_generation_suffix[next]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[le_occ_prefix_dfs] >> gvs[] >>
  Cases_on `?op. le_transfer_generates ctx (EL s.vs_inst_idx bb.bb_instructions) key op`
  >- (pop_assum (qx_choose_then `op` assume_tac) >>
      `df_at NONE (load_analyze ctx fn) s.vs_current_bb (SUC s.vs_inst_idx) =
       load_transfer ctx (EL s.vs_inst_idx bb.bb_instructions)
         (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)` by
        (irule le_analyze_step_transfer >> simp[]) >>
      `vs = [op]` by metis_tac[le_transfer_generates_lookup, optionTheory.SOME_11] >>
      gvs[] >> qexistsl [`es`, `bb`, `s.vs_inst_idx`, `k`, `s`, `u`, `[]`, `op`] >> simp[]) >>
  `FLOOKUP (unwrap_load_lattice
     (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME vs` by
    (drule_at (Pat `FLOOKUP _ _ = SOME _`) le_analyze_list_step >> simp[] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`ctx`, `key`, `vs`, `accept`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qexistsl [`pre`, `bb'`, `n`, `fuel`, `u'`, `t`,
    `suffix ++ [StepOcc bb s.vs_inst_idx k s u]`, `op`] >>
  simp[le_retained_key_occ_def, APPEND_ASSOC] >> metis_tac[]
QED

Resume le_occ_prefix_generation_suffix[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[le_occ_prefix_dfs] >>
  `active_inst fn i s` by metis_tac[le_occ_prefix_active] >>
  `fn_cfg_edge fn bb.bb_label u.vs_current_bb` by
    metis_tac[le_active_terminator_edge] >>
  `bb.bb_label = s.vs_current_bb /\ p.vs_current_bb = u.vs_current_bb` by
    metis_tac[lookup_block_label, eval_phis_preserves_current_bb] >>
  `MEM u.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[fn_cfg_edge_in_dfs_pre] >>
  `MEM bb.bb_label (cfg_preds_of (cfg_analyze fn) u.vs_current_bb)` by
    (gvs[fn_cfg_edge_def] >>
     metis_tac[cfg_edge_symmetry_uncond, bb_succs_in_cfg_succs,
       wf_function_def, lookup_block_label]) >> gvs[] >>
  `unwrap_load_lattice (df_at NONE (load_analyze ctx fn) u.vs_current_bb
     (phi_prefix_length next.bb_instructions)) =
   unwrap_load_lattice (df_at NONE (load_analyze ctx fn) u.vs_current_bb 0)` by
    (irule le_analyze_phi_prefix_lookup >> simp[]) >>
  `FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
     u.vs_current_bb 0)) key = SOME vs` by metis_tac[] >>
  `?m. df_boundary NONE (load_analyze ctx fn) s.vs_current_bb = SOME m` by
    metis_tac[le_analyze_boundary_some] >>
  drule_at (Pat `FLOOKUP _ _ = SOME _`) le_analyze_selected_predecessor >>
  simp[] >> disch_then (qspecl_then [`s.vs_current_bb`, `m`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `ws` strip_assume_tac) >>
  `FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn)
     s.vs_current_bb)) key = SOME ws` by simp[unwrap_load_lattice_def] >>
  `?exit. df_at NONE (load_analyze ctx fn) s.vs_current_bb
     (LENGTH bb.bb_instructions) = SOME exit` by
    (irule le_analyze_at_some >> simp[]) >>
  drule_at (Pat `FLOOKUP (unwrap_load_lattice (df_boundary _ _ _)) _ = SOME _`)
    le_analyze_selected_exit >> simp[] >>
  disch_then (qx_choose_then `zs` strip_assume_tac) >>
  `FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
     s.vs_current_bb (LENGTH bb.bb_instructions))) key = SOME zs` by
    simp[unwrap_load_lattice_def] >>
  `zs <> []` by metis_tac[le_analyze_point_lookup_nonempty] >>
  `EVERY accept zs` by
    (gvs[EVERY_MEM] >> metis_tac[]) >>
  `SUC s.vs_inst_idx = LENGTH bb.bb_instructions` by
    (`bb_well_formed bb` by metis_tac[wf_function_bb_well_formed, lookup_block_MEM] >>
     gvs[bb_well_formed_def] >> metis_tac[]) >>
  `!op. ~le_transfer_generates ctx (EL s.vs_inst_idx bb.bb_instructions) key op` by
    metis_tac[le_configured_terminator_no_generation] >>
  `FLOOKUP (unwrap_load_lattice
     (df_at NONE (load_analyze ctx fn) s.vs_current_bb (SUC s.vs_inst_idx))) key = SOME zs` by simp[unwrap_load_lattice_def] >>
  `FLOOKUP (unwrap_load_lattice
     (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME zs` by
    (drule_at (Pat `FLOOKUP _ _ = SOME _`) le_analyze_list_step >> simp[] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`ctx`, `key`, `zs`, `accept`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qexistsl [`pre`, `bb'`, `n`, `fuel`, `u'`, `t`,
    `suffix ++ [StepOcc bb s.vs_inst_idx k s u; PhiOcc next u p]`, `op`] >>
  simp[le_retained_key_occ_def, APPEND_ASSOC] >>
  conj_tac >- gvs[unwrap_load_lattice_def] >>
  metis_tac[lookup_block_label]
QED
Finalise le_occ_prefix_generation_suffix

Triviality le_homogeneous_retained_key_occ:
  le_homogeneous_retained_occ ctx fn graph key r e <=>
  le_retained_key_occ ctx fn key (\op. normalize_operand graph [] op = r) e
Proof
  Cases_on `e` >> simp[le_homogeneous_retained_occ_def, le_retained_key_occ_def]
QED

Theorem le_occ_prefix_homogeneous_suffix:
  !C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
  !ctx graph key vs r.
  wf_function fn /\ fn_inst_wf fn /\ le_configured_context ctx /\
  ctx.lctx_dfg = dfg_build_function fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME vs /\
  vs <> [] /\ EVERY (\op. normalize_operand graph [] op = r) vs ==>
  ?pre bb n fuel u t suffix op.
    es = pre ++ StepOcc bb n fuel u t :: suffix /\
    le_transfer_generates ctx (EL n bb.bb_instructions) key op /\
    normalize_operand graph [] op = r /\
    FLOOKUP (unwrap_load_lattice
      (df_at NONE (load_analyze ctx fn) bb.bb_label (SUC n))) key = SOME [op] /\
    EVERY (le_homogeneous_retained_occ ctx fn graph key r) suffix
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule le_occ_prefix_generation_suffix >>
  disch_then (qspecl_then [`ctx`, `key`, `vs`, `\op. normalize_operand graph [] op = r`] mp_tac) >>
  simp[EVERY_MEM, le_homogeneous_retained_key_occ]
QED

Theorem le_homogeneous_step_presence:
  le_homogeneous_retained_occ ctx fn graph key r (StepOcc bb n fuel u t) ==>
  ?vs. FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) bb.bb_label n)) key = SOME vs /\
    FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) bb.bb_label (SUC n))) key = SOME vs /\
    (!op. vs = [op] ==> ~le_transfer_generates ctx (EL n bb.bb_instructions) key op)
Proof
  simp[le_homogeneous_retained_occ_def] >> metis_tac[]
QED

Theorem le_homogeneous_phi_presence:
  le_homogeneous_retained_occ ctx fn graph key r (PhiOcc bb u t) ==>
  ?vs. FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) bb.bb_label 0)) key = SOME vs
Proof
  simp[le_homogeneous_retained_occ_def] >> metis_tac[]
QED

Triviality le_empty_graph_retained_singleton:
  wf_function fn /\ fn_inst_wf fn /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ MEM e es /\
  le_homogeneous_retained_occ ctx fn dfg_empty key op e ==>
  le_singleton_retained_occ ctx fn key op e
Proof
  strip_tac >>
  `!x. normalize_operand dfg_empty [] x = x` by
    (Cases >> simp[normalize_operand_def, dfg_empty_def]) >>
  `!bb n vs. MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
      n <= LENGTH bb.bb_instructions /\
      FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
        bb.bb_label n)) key = SOME vs /\ EVERY (\x. x = op) vs ==> vs = [op]` by
    (rpt strip_tac >>
     `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
       (irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
     `MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre` by
       (drule fn_reachable_cfg_analyze >> strip_tac >>
        drule cfg_analyze_reachable_sets >> simp[EXTENSION] >> metis_tac[]) >>
     irule le_analyze_point_singleton_selection >> fs[EVERY_MEM] >> metis_tac[MEM]) >>
  namedCases_on `e` ["bb n fuel u t", "bb u t"]
  >- (drule_all le_occ_step_static >> strip_tac >>
      `n <= LENGTH bb.bb_instructions` by decide_tac >>
      fs[le_homogeneous_retained_occ_def, le_singleton_retained_occ_def] >>
      qpat_x_assum `!bb n vs. _ ==> vs = [op]`
        (qspecl_then [`bb`, `n`, `vs`] mp_tac) >> simp[]) >>
  drule_all le_occ_phi_static >> strip_tac >>
  fs[le_homogeneous_retained_occ_def, le_singleton_retained_occ_def] >>
  qpat_x_assum `!bb n vs. _ ==> vs = [op]`
    (qspecl_then [`bb`, `0`, `vs`] mp_tac) >> simp[]
QED

Theorem le_homogeneous_occ_value_no_write:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_occ_prefix C fn s0 es i s /\ MEM e es /\
  le_homogeneous_retained_occ ctx fn ctx.lctx_dfg key (Var v) e ==>
  v NOTIN le_occ_writes e
Proof
  strip_tac >>
  Cases_on `e`
  >- (drule_all le_occ_step_static >> strip_tac >>
      fs[le_homogeneous_retained_occ_def, le_occ_writes_def] >> strip_tac >>
      drule_all le_ordinary_definition_normalized_cut >> simp[]) >>
  drule_all le_occ_phi_static >> strip_tac >>
  fs[le_homogeneous_retained_occ_def, le_occ_writes_def] >>
  strip_tac >> fs[le_phi_outputs_def, MEM_FLAT, MEM_MAP] >>
  `MEM i' b.bb_instructions` by
    (fs[le_phi_prefix_take] >> metis_tac[MEM_TAKE]) >>
  `i'.inst_opcode = PHI` by
    (mp_tac (Q.SPEC `b.bb_instructions` phi_prefix_all_phi) >>
     fs[le_phi_prefix_take, EVERY_MEM]) >>
  metis_tac[le_phi_definition_normalized_cut]
QED

Definition le_frozen_occ_coordinates_def:
  le_frozen_occ_coordinates original fn e live <=>
    case (e,live) of
     (StepOcc ob n _ _ _, StepOcc bb k _ _ _) =>
       MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label /\
       fn_reachable original ob.bb_label /\ n < LENGTH ob.bb_instructions /\
       k = LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n
   | (PhiOcc ob _ _, PhiOcc bb _ _) =>
       MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label /\
       fn_reachable original ob.bb_label
   | _ => F
End

Theorem le_frozen_homogeneous_occ_value_no_write:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  fn_entry_label original = fn_entry_label fn /\ fn_cfg_edge original = fn_cfg_edge fn /\
  fn_labels original = fn_labels fn /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !k. k < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
        bb.bb_instructions).inst_outputs = (EL k ob.bb_instructions).inst_outputs /\
      !u. def_available_at original ob (SOME (EL k ob.bb_instructions)) u ==>
          def_available_at fn bb
            (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
              bb.bb_instructions)) u) /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label original))
    (cfg_analyze original) original.fn_blocks) (cfg_analyze original).cfg_dfs_pre
    (load_analyze ctx original) /\
  le_homogeneous_retained_occ ctx original graph key (Var v) e /\
  le_frozen_occ_coordinates original fn e live ==>
  v NOTIN le_occ_writes live
Proof
  strip_tac >>
  namedCases_on `e` ["ob n fuel u t", "ob u t"] >>
  namedCases_on `live` ["bb k fuel' p q", "bb p q"] >>
  gvs[le_frozen_occ_coordinates_def, le_homogeneous_retained_occ_def,
      le_occ_writes_def, EVERY_MEM] >>
  strip_tac
  >- suspend "ordinary"
  >> suspend "phi"
QED

Resume le_frozen_homogeneous_occ_value_no_write[ordinary]:
  `LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions` by metis_tac[] >>
  `n <= LENGTH ob.bb_instructions` by decide_tac >>
  `LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n <
    LENGTH bb.bb_instructions` by decide_tac >>
  `!k. k < n ==> LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k <
      LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n` by simp[] >>
  mp_tac (Q.INST [`original` |-> `original`, `fn` |-> `fn`, `ob` |-> `ob`,
    `db` |-> `bb`, `ctx` |-> `ctx`, `graph` |-> `graph`, `key` |-> `key`,
    `n` |-> `n`, `v` |-> `v`, `vs` |-> `vs`,
    `d` |-> `LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n`]
    le_frozen_definition_normalized_cut) >>
  simp[] >> metis_tac[]
QED

Resume le_frozen_homogeneous_occ_value_no_write[phi]:
  fs[le_phi_outputs_def, MEM_FLAT, MEM_MAP] >>
  `MEM i bb.bb_instructions` by
    (fs[le_phi_prefix_take] >> metis_tac[MEM_TAKE]) >>
  `?d. d < LENGTH bb.bb_instructions /\ EL d bb.bb_instructions = i` by metis_tac[MEM_EL] >>
  mp_tac (Q.INST [`original` |-> `original`, `fn` |-> `fn`, `ob` |-> `ob`,
    `db` |-> `bb`, `ctx` |-> `ctx`, `graph` |-> `graph`, `key` |-> `key`,
    `n` |-> `0`, `v` |-> `v`, `vs` |-> `vs`, `d` |-> `d`]
    le_frozen_definition_normalized_cut) >>
  simp[] >> metis_tac[]
QED
Finalise le_frozen_homogeneous_occ_value_no_write

Theorem le_frozen_generator_copy_normalize_post:
  le_reachable_ssa original /\ wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  le_occ_prefix C fn s0 es i s /\ MEM (StepOcc bb k fuel u t) es /\
  le_copy_graph_sound graph es /\
  MEM ob original.fn_blocks /\ fn_reachable original ob.bb_label /\
  n < LENGTH ob.bb_instructions /\
  (EL k bb.bb_instructions).inst_outputs = (EL n ob.bb_instructions).inst_outputs /\
  (!v. def_available_at original ob (SOME (EL n ob.bb_instructions)) v ==>
    def_available_at fn bb (SOME (EL k bb.bb_instructions)) v) /\
  le_transfer_generates ctx (EL n ob.bb_instructions) key op ==>
  eval_operand (normalize_operand graph [] op) t = eval_operand op t
Proof
  strip_tac >>
  drule_all le_occ_prefix_step_before >> strip_tac >>
  drule_all le_occ_step_static >> strip_tac >>
  `le_occ_valid C fn (StepOcc bb k fuel u t)` by metis_tac[le_occ_prefix_member] >>
  `le_copy_graph_sound graph (before ++ [StepOcc bb k fuel u t])` by
    (irule le_copy_graph_sound_subset >> simp[] >> metis_tac[]) >>
  qpat_x_assum `le_transfer_generates _ _ _ _` mp_tac >>
  simp[le_transfer_generates_def] >> strip_tac
  >- (gvs[eval_operand_def] >>
      irule le_occ_output_copy_normalize_post >>
      fs[le_occ_valid_def] >> metis_tac[MEM]) >>
  `(EL n ob.bb_instructions).inst_opcode <> PHI` by
    gvs[le_configured_context_def, memory_config_def, storage_config_def,
      transient_config_def, dload_config_def, calldataload_config_def] >>
  `!v. op = Var v ==> def_available_at fn bb (SOME (EL k bb.bb_instructions)) v` by
    (rpt strip_tac >> first_x_assum irule >>
     irule le_reachable_ssa_ordinary_available >> metis_tac[EL_MEM, MEM]) >>
  `le_copy_graph_sound graph before` by metis_tac[le_copy_graph_sound_subset] >>
  irule le_occ_available_copy_normalize_post >>
  fs[le_occ_valid_def] >> metis_tac[]
QED

Theorem le_homogeneous_occ_read_local:
  wf_function fn /\ fn_inst_wf fn /\
  le_configured_context ctx /\ (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_occ_prefix C fn s0 es i s /\ MEM e es /\
  (!b n fuel x y. MEM (StepOcc b n fuel x y) es ==>
    le_inst_operands_valid ctx.lctx_dfg (EL n b.bb_instructions) x) /\
  le_homogeneous_retained_occ ctx fn graph key r e /\
  le_absolute_key ctx.lctx_addr_space key /\
  le_key_address ctx.lctx_addr_space key (le_occ_pre e) = SOME a /\
  a < dimword (:256) ==>
  le_read_address ctx.lctx_addr_space a (le_occ_after e) =
  le_read_address ctx.lctx_addr_space a (le_occ_pre e)
Proof
  strip_tac >> Cases_on `e`
  >- (`le_occ_valid C fn (StepOcc b n n0 v v0)` by
        metis_tac[le_occ_prefix_member] >>
      `MEM b.bb_label (cfg_analyze fn).cfg_dfs_pre` by
        metis_tac[le_occ_step_dfs] >>
      `inst_wf (EL n b.bb_instructions)` by metis_tac[le_occ_step_wf] >>
      `df_at NONE (load_analyze ctx fn) b.bb_label (SUC n) =
        load_transfer ctx (EL n b.bb_instructions)
          (df_at NONE (load_analyze ctx fn) b.bb_label n)` by
        (irule le_analyze_step_transfer >> fs[le_occ_valid_def] >>
         metis_tac[lookup_block_label]) >>
      fs[le_read_address_occ_after, le_occ_pre_def, le_occ_post_def,
         le_occ_valid_def, le_homogeneous_retained_occ_def] >>
      irule le_configured_retained_step_read_local >> metis_tac[]) >>
  `le_occ_valid C fn (PhiOcc b v v0)` by metis_tac[le_occ_prefix_member] >>
  metis_tac[le_phi_read_occ_after]
QED


Theorem le_homogeneous_occ_key_no_write:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_occ_prefix C fn s0 h i s /\ MEM q h /\
  le_homogeneous_retained_occ ctx fn graph (LK_Op (Var x)) r q ==>
  x NOTIN le_occ_writes q
Proof
  strip_tac >>
  irule le_present_occ_key_no_write >>
  qexistsl [`C`, `ctx`, `h`, `fn`, `i`, `s`, `s0`] >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> gvs[] >> metis_tac[le_homogeneous_step_presence]) >>
  rpt strip_tac >> gvs[] >> metis_tac[le_homogeneous_phi_presence]
QED

Theorem le_occ_prefix_homogeneous_generator_value:
  le_occ_prefix C fn s0 es i s /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  (!bb n fuel u t. MEM (StepOcc bb n fuel u t) es ==>
    le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u) /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME vs /\
  vs <> [] /\ EVERY (\op. normalize_operand graph [] op = r) vs ==>
  ?pre bb n fuel u t suffix op w.
    es = pre ++ StepOcc bb n fuel u t :: suffix /\
    le_transfer_generates ctx (EL n bb.bb_instructions) key op /\
    normalize_operand graph [] op = r /\
    le_key_read ctx.lctx_addr_space key s = SOME w /\ eval_operand op t = SOME w /\
    EVERY (le_homogeneous_retained_occ ctx fn graph key r) suffix
Proof
  strip_tac >> drule_all le_occ_prefix_homogeneous_suffix >> strip_tac >>
  qpat_x_assum `es = _` SUBST_ALL_TAC >>
  `MEM (StepOcc bb n fuel u t) (pre ++ StepOcc bb n fuel u t::suffix)` by simp[] >>
  `le_occ_valid C fn (StepOcc bb n fuel u t)` by metis_tac[le_occ_prefix_member] >>
  `MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
   n < LENGTH bb.bb_instructions /\
   (EL n bb.bb_instructions).inst_opcode <> PHI` by
    (irule le_occ_step_static >> simp[] >> metis_tac[MEM_APPEND, MEM]) >>
  `(!v. key = LK_Op (Var v) ==> ~MEM v (EL n bb.bb_instructions).inst_outputs)` by
    (rpt strip_tac >> gvs[] >> drule_all le_generator_key_output_separate >> simp[]) >>
  `le_absolute_key ctx.lctx_addr_space key` by metis_tac[le_generated_key_absolute] >>
  `step_inst fuel C (EL n bb.bb_instructions) u = OK t` by fs[le_occ_valid_def] >>
  `le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u` by metis_tac[] >>
  `le_key_read ctx.lctx_addr_space key t = eval_operand op t` by
    (irule le_configured_generation_read_local >> simp[] >> metis_tac[]) >>
  drule_all le_configured_generation_address_local >> strip_tac >>
  `!v. key = LK_Op (Var v) ==> EVERY (\q. v NOTIN le_occ_writes q) suffix` by
    suspend "key" >>
  `le_key_address ctx.lctx_addr_space key s = le_key_address ctx.lctx_addr_space key t` by
    (drule_all le_prefix_suffix_key_address >> simp[le_occ_post_def]) >>
  `le_read_address ctx.lctx_addr_space a s = le_read_address ctx.lctx_addr_space a t` by
    suspend "read" >>
  `?w. le_read_address ctx.lctx_addr_space a s = SOME w` by
    gvs[le_configured_context_def, memory_config_def, storage_config_def,
        transient_config_def, dload_config_def, calldataload_config_def] >>
  pop_assum strip_assume_tac >>
  qexistsl [`pre`, `bb`, `n`, `fuel`, `u`, `t`, `suffix`, `op`, `w`] >>
  simp[] >> gvs[le_key_read_def]
QED

Resume le_occ_prefix_homogeneous_generator_value[key]:
  rpt gen_tac >> disch_tac >> simp[EVERY_MEM] >> gen_tac >> disch_tac >>
  `le_homogeneous_retained_occ ctx fn graph (LK_Op (Var v)) r q` by
    fs[EVERY_MEM] >>
  match_mp_tac (Q.INST [`C` |-> `C`, `ctx` |-> `ctx`, `fn` |-> `fn`,
    `graph` |-> `graph`, `h` |-> `pre ++ StepOcc bb n fuel u t :: suffix`,
    `i` |-> `i`, `r` |-> `r`, `s` |-> `s`, `s0` |-> `s0`]
    le_homogeneous_occ_key_no_write) >> simp[]
QED

Resume le_occ_prefix_homogeneous_generator_value[read]:
  `le_occ_chain (le_occ_after (StepOcc bb n fuel u t)) suffix s` by
    (drule le_occ_prefix_chain >> simp[le_occ_chain_append, le_occ_chain_def] >> metis_tac[]) >>
  `EVERY (le_occ_valid C fn) suffix` by
    (drule le_occ_prefix_valid >> simp[]) >>
  `EVERY (\q. !a. le_key_address ctx.lctx_addr_space key (le_occ_pre q) = SOME a /\
    a < dimword (:256) ==>
    le_read_address ctx.lctx_addr_space a (le_occ_after q) =
    le_read_address ctx.lctx_addr_space a (le_occ_pre q)) suffix` by
    (simp[EVERY_MEM] >> rpt strip_tac >> irule le_homogeneous_occ_read_local >>
     simp[] >> qexistsl [`C`, `pre ++ StepOcc bb n fuel u t::suffix`, `fn`,
       `graph`, `i`, `key`, `r`, `s`, `s0`] >>
     simp[] >> reverse conj_tac
     >- (qpat_x_assum `EVERY (le_homogeneous_retained_occ _ _ _ _ _) _` mp_tac >>
         simp[EVERY_MEM]) >>
     gvs[MEM_APPEND, MEM] >> metis_tac[]) >>
  `le_key_address ctx.lctx_addr_space key (le_occ_after (StepOcc bb n fuel u t)) = SOME a` by
    simp[le_absolute_key_after_post, le_occ_post_def] >>
  drule_all le_occ_chain_retained_read >> simp[le_read_address_occ_after, le_occ_post_def]
QED

Finalise le_occ_prefix_homogeneous_generator_value

Theorem le_occ_prefix_singleton_generator_witness:
  le_occ_prefix C fn s0 h i s /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  (!bb n fuel u t. MEM (StepOcc bb n fuel u t) h ==>
    le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u) /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME [op] /\
  (!pre bb n fuel u t mid.
    h = pre ++ StepOcc bb n fuel u t :: mid /\
    le_transfer_generates ctx (EL n bb.bb_instructions) key op /\
    EVERY (le_singleton_retained_occ ctx fn key op) mid ==>
    (!ml w. key = LK_Loc ml /\
      eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w ==>
      le_location_range
        (sites (pre ++ [StepOcc bb n fuel u t]) (le_occ_after (StepOcc bb n fuel u t)))
        ml (w2n w) (addr_space_word_scale ctx.lctx_addr_space)) /\
    (!ml aid. key = LK_Loc ml /\ ml.ml_alloca = SOME (Allocation aid) ==>
      sites h s aid =
      sites (pre ++ [StepOcc bb n fuel u t]) (le_occ_after (StepOcc bb n fuel u t)) aid) /\
    (!a. le_key_address_at
      (sites (pre ++ [StepOcc bb n fuel u t]) (le_occ_after (StepOcc bb n fuel u t)))
      ctx.lctx_addr_space key (le_occ_after (StepOcc bb n fuel u t)) = SOME a ==>
      EVERY (le_occ_keeps ctx.lctx_addr_space a) mid)) ==>
  ?a g mid. le_lattice_witness ctx sites dfg_empty key op op a h s g mid
Proof
  strip_tac >>
  `!x. normalize_operand dfg_empty [] x = x` by
    (Cases >> simp[normalize_operand_def, dfg_empty_def]) >>
  drule le_occ_prefix_homogeneous_suffix >>
  disch_then (qspecl_then [`ctx`, `dfg_empty`, `key`, `[op]`, `op`] mp_tac) >>
  simp[] >> strip_tac >>
  qabbrev_tac `g = StepOcc bb n fuel u t` >>
  `MEM g h` by simp[] >>
  `le_occ_valid C fn g` by metis_tac[le_occ_prefix_member] >>
  `EVERY (le_singleton_retained_occ ctx fn key op) suffix` by
    (fs[EVERY_MEM] >> rpt strip_tac >> irule le_empty_graph_retained_singleton >>
     metis_tac[MEM_APPEND, MEM]) >>
  qpat_x_assum `!pre bb n fuel u t mid. _ ==> _`
    (qspecl_then [`pre`, `bb`, `n`, `fuel`, `u`, `t`, `suffix`] mp_tac) >>
  impl_tac >- fs[Abbr `g`] >>
  qpat_assum `Abbrev (g = _)`
    (fn th => PURE_REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  strip_tac >>
  `!x. key = LK_Op (Var x) ==> ~MEM x (EL n bb.bb_instructions).inst_outputs` by
    (`MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\ n < LENGTH bb.bb_instructions` by
       (fs[Abbr `g`] >> metis_tac[le_occ_step_static]) >>
     metis_tac[le_generator_key_output_separate]) >>
  `step_inst fuel C (EL n bb.bb_instructions) u = OK t` by
    fs[Abbr `g`, le_occ_valid_def] >>
  `le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u` by
    (fs[Abbr `g`] >> metis_tac[]) >>
  qspec_then `sites (pre ++ [g]) (le_occ_after g)` mp_tac
    (Q.GEN `sites` (Q.INST [`inst` |-> `EL n bb.bb_instructions`, `s` |-> `u`]
      le_configured_generation_address_at)) >>
  impl_tac >- simp[] >> strip_tac >>
  `le_occ_post g = t` by simp[Abbr `g`, le_occ_post_def] >>
  `le_key_address_at (sites (pre ++ [g]) (le_occ_after g)) ctx.lctx_addr_space
      key (le_occ_after g) = SOME a` by simp[le_key_address_at_occ_after] >>
  `EVERY (\q. !x. (op = Var x \/ key = LK_Op (Var x)) ==>
      x NOTIN le_occ_writes q) suffix` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     `MEM q h` by simp[] >>
     metis_tac[le_retained_occ_value_no_write, le_retained_occ_key_no_write]) >>
  `h = pre ++ g::suffix` by
    (qpat_x_assum `h = _` SUBST1_TAC >>
     PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  `le_key_address_at (sites h s) ctx.lctx_addr_space key s = SOME a` by
    (irule EQ_TRANS >> irule_at Any le_occ_prefix_kept_key_address >>
     qexistsl [`sites (pre ++ [g]) (le_occ_after g)`, `s0`, `pre`, `suffix`,
       `i`, `g`, `fn`, `C`] >>
     conj_tac >- metis_tac[] >>
     conj_tac
     >- (simp[EVERY_MEM] >> rpt strip_tac >>
         qpat_x_assum `EVERY (\q. !x. _ \/ _ ==> _) suffix`
           (mp_tac o REWRITE_RULE[EVERY_MEM]) >> simp[] >>
         qexists_tac `q` >> simp[] >> qexists_tac `x` >> simp[]) >>
     simp[]) >>
  qexistsl [`a`, `g`, `suffix`] >> simp[le_lattice_witness_def] >>
  qexistsl [`bb`, `n`, `fuel`, `u`, `t`] >>
  simp[Abbr `g`]
QED

Theorem le_occ_prefix_homogeneous_generator_read:
  le_occ_prefix C fn s0 es i s /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  (!bb n fuel u t. MEM (StepOcc bb n fuel u t) es ==>
    le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u) /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME vs /\
  vs <> [] /\ EVERY (\op. normalize_operand graph [] op = r) vs ==>
  ?pre bb n fuel u t suffix op.
    es = pre ++ StepOcc bb n fuel u t :: suffix /\
    le_transfer_generates ctx (EL n bb.bb_instructions) key op /\
    normalize_operand graph [] op = r /\
    le_key_read ctx.lctx_addr_space key s = eval_operand op t /\
    EVERY (le_homogeneous_retained_occ ctx fn graph key r) suffix
Proof
  strip_tac >> drule_all le_occ_prefix_homogeneous_generator_value >> metis_tac[]
QED

Theorem le_occ_prefix_homogeneous_current_local:
  le_occ_prefix C fn s0 es i s /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  (!bb n fuel u t. MEM (StepOcc bb n fuel u t) es ==>
    le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u) /\
  (!bb n fuel u t op. MEM (StepOcc bb n fuel u t) es /\
    le_transfer_generates ctx (EL n bb.bb_instructions) key op ==>
    le_chain_valid ctx.lctx_dfg [] op t) /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME vs /\
  vs <> [] /\ EVERY (\op. normalize_operand ctx.lctx_dfg [] op = r) vs ==>
  le_key_read ctx.lctx_addr_space key s = eval_operand r s
Proof
  strip_tac >> drule_all le_occ_prefix_homogeneous_generator_read >> strip_tac >>
  qpat_x_assum `es = _` SUBST_ALL_TAC >>
  `le_chain_valid ctx.lctx_dfg [] op t` by metis_tac[MEM_APPEND, MEM] >>
  `eval_operand op t = eval_operand r t` by metis_tac[le_chain_valid_eval] >>
  `eval_operand r s = eval_operand r t` by suspend "operand" >>
  simp[]
QED

Resume le_occ_prefix_homogeneous_current_local[operand]:
  irule le_key_address_operand_injective >> qexists `ctx.lctx_addr_space` >>
  `!v. LK_Op r = LK_Op (Var v) ==> EVERY (\q. v NOTIN le_occ_writes q) suffix` by
    (rpt gen_tac >> disch_tac >> gvs[] >> simp[EVERY_MEM] >>
     gen_tac >> disch_tac >> irule le_homogeneous_occ_value_no_write >>
     qexistsl [`C`, `ctx`, `pre ++ StepOcc bb n fuel u t::suffix`, `fn`, `i`, `key`, `s`, `s0`] >>
     simp[] >> metis_tac[EVERY_MEM]) >>
  `le_absolute_key ctx.lctx_addr_space (LK_Op r)` by simp[le_absolute_key_def] >>
  drule_all le_prefix_suffix_key_address >> simp[le_occ_post_def]
QED
Finalise le_occ_prefix_homogeneous_current_local

Theorem le_homogeneous_occ_read:
  wf_function fn /\ fn_inst_wf fn /\
  le_configured_context ctx /\ (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_occ_prefix C fn s0 es i s /\ MEM e es /\
  (!b n fuel x y. MEM (StepOcc b n fuel x y) es ==> dfg_assigns_sound ctx.lctx_dfg x) /\
  le_homogeneous_retained_occ ctx fn graph key r e /\
  le_absolute_key ctx.lctx_addr_space key /\
  le_key_address ctx.lctx_addr_space key (le_occ_pre e) = SOME a /\
  a < dimword (:256) ==>
  le_read_address ctx.lctx_addr_space a (le_occ_after e) =
  le_read_address ctx.lctx_addr_space a (le_occ_pre e)
Proof
  strip_tac >> irule le_homogeneous_occ_read_local >> simp[] >>
  qexistsl [`C`, `es`, `fn`, `graph`, `i`, `key`, `r`, `s`, `s0`] >> simp[] >>
  metis_tac[le_dfg_sound_inst_operands_valid]
QED

Theorem le_occ_prefix_homogeneous_current:
  le_occ_prefix C fn s0 es i s /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  (!bb n fuel u t. MEM (StepOcc bb n fuel u t) es ==>
    dfg_assigns_sound ctx.lctx_dfg u /\ dfg_assigns_sound ctx.lctx_dfg t) /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME vs /\
  vs <> [] /\ EVERY (\op. normalize_operand ctx.lctx_dfg [] op = r) vs ==>
  le_key_read ctx.lctx_addr_space key s = eval_operand r s
Proof
  strip_tac >> irule le_occ_prefix_homogeneous_current_local >> simp[] >>
  qexistsl [`C`, `es`, `fn`, `i`, `s0`, `vs`] >> simp[] >>
  metis_tac[le_dfg_sound_inst_operands_valid, le_dfg_sound_chain_valid]
QED

Theorem le_occ_prefix_store_test_current:
  le_occ_prefix C fn s0 es i s /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  (!bb n fuel u t. MEM (StepOcc bb n fuel u t) es ==>
    dfg_assigns_sound ctx.lctx_dfg u /\ dfg_assigns_sound ctx.lctx_dfg t) /\
  dfg_assigns_sound ctx.lctx_dfg s /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME vs /\
  vs <> [] /\
  EVERY (\a. case (a,value) of (Var _,Var _) =>
    normalize_operand ctx.lctx_dfg [] a = normalize_operand ctx.lctx_dfg [] value
    | _ => a = value) vs ==>
  le_key_read ctx.lctx_addr_space key s = eval_operand value s
Proof
  strip_tac >>
  `EVERY (\op. normalize_operand ctx.lctx_dfg [] op =
     normalize_operand ctx.lctx_dfg [] value) vs` by
    (gvs[EVERY_MEM] >> rpt strip_tac >>
     first_x_assum drule >> Cases_on `op` >> Cases_on `value` >> simp[]) >>
  `le_key_read ctx.lctx_addr_space key s =
     eval_operand (normalize_operand ctx.lctx_dfg [] value) s` by
    (irule le_occ_prefix_homogeneous_current >> simp[] >>
     qexistsl [`C`, `es`, `fn`, `i`, `s0`, `vs`] >> gvs[] >>
     first_assum ACCEPT_TAC) >>
  metis_tac[normalize_operand_eval_proof]
QED

(* Reachable-discharge audit for the explicit DFG premises above.
   These theorems are semantic boundaries, not yet a wrapper discharging
   those premises from the frozen theorem.

   For each StepOcc bb n fuel u t, le_occ_prefix_member and
   le_occ_valid_def supply the successful step; le_occ_step_wf supplies
   inst_wf, and lookup_block_MEM supplies block membership.  The frozen
   universal step premise supplies soundness at t with index reset IF
   all five invariants hold at u with index reset.  dfg_assigns_sound
   depends only on vs_vars (and hence ignores index reset).  This gives
   precisely the extra generator-post-state soundness used at line 282,
   not merely soundness of the generator input.

   Propagating the five invariants to every reached input is still an
   integration obligation.  The start and block clauses of le_occ_prefix
   require whole-batch PHI preservation before the next step.  The frozen
   PHI premise supplies its DFG component at reachable blocks; the empty
   BP result makes bp_ptr_sound and bp_ptrs_bounded vacuous; and
   venomExecProofs.eval_phis_preserves_alloca_fields supplies the unchanged
   allocation fields for allocas_non_overlapping and allocas_in_word.
   Index changes between occurrences affect none of these predicates.
   Initial nonoverlap comes from alloca_inv.  DFS reachability is needed
   to apply the frozen PHI premise (le_occ_phi_static gives it).

   No reached-invariant induction is claimed here.  In particular the
   step premise cannot be applied using DFG soundness alone.  A separate
   checked occurrence-invariant wrapper must discharge that induction
   before the exact store-test theorem is used under the frozen premises.
*)
