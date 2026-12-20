Theory loadElimFrozenLattice
Ancestors
  loadElimOccurrence loadElimKeyRead loadElimPaddedNoncall
  loadElimMemoryRel loadElimStructuralAvailability loadElimOccurrencePredecessor
  loadElimLatestRead loadElimBoundaryProvenance loadElimKeyShapeInvariant
  loadElimPhiCapture loadElimInitialEntryActions loadElimOccurrenceInversion
  loadElimPhiTransport loadElimActionFreshness loadElimTargetWrites
  loadElimOperationalHistory loadElimHistoryHelpers
  loadElimHomogeneousCurrentness loadElimStructuralCurrentness
  loadElimReachedSourceAgreement loadElimDefinitionCuts loadElimStaticGeneration
  loadElimSelectedGeneration loadElimTransferProvenance
  loadElimAbsoluteKey loadElimSingletonCurrentness
  loadElimAssignSemantics loadElimCopyGraph loadElimReachedNormalize
  loadElimConfiguredGeneration loadElimKeyReadOperational
  loadElimGenerationSound loadElimLastWriter loadElimDefs
  loadElimOriginHelpers loadElimRoundNames loadElimRoundStructure
  loadElimActualGeneration loadElimSolverProvenance
  loadElimStaticAvailability loadElimNormalizedCuts loadElimReachableSSA
  loadElimReachableNormalize passSharedDefs dfgDefs indexedLists
  loadElimReachedStore loadElimReplacementSound contextCodegenRel
  loadElimStaticPointClosure loadElimResultComposition makeSsaCurrentWfSsa[qualified,ignore_grammar]
  cfgTransformProofs cfgTransform
  stateFrame venomExecSemantics venomExecProps venomExecProofs venomFnInstsProofs venomState venomWf venomWfProps
  memLocDefs list rich_list
  finite_map pred_set arithmetic
  o2RootOccurrence loadElimSites loadElimOccurrenceRead loadElimExitCurrentness
  loadElimDynRooted loadElimTraceOccurrences o2DynRootsDefs o1PassLift
  loadElimStaticPhiInputs loadElimLatestRetention pointerConfinedDefs
  basePtrDefs loadElimOperandValidity loadElimSingletonSuffix loadElimSingletonAvailability
  loadElimTableRootFresh loadElimStaticRooted o2FmpLoweringHandoffDefs loadElimOccurrenceCoverage loadElimDynArith

Definition le_frozen_lattice_sound_def:
  le_frozen_lattice_sound C original fn sites demanded space result s0 <=>
    (!h i s bb orig n key op.
      le_occ_prefix C fn s0 h i s /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
      s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
      FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key =
        SOME [op] /\ demanded h s key ==>
      ?w. le_key_read_at (sites h s) space key s = SOME w /\ eval_operand op s = SOME w) /\
    (!h i s bb orig n key vs pre join u p suffix.
      le_occ_prefix C fn s0 h i s /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
      s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
      FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key =
        SOME vs /\ 1 < LENGTH vs /\
      h = pre ++ PhiOcc join u p :: suffix /\
      join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
      (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) /\
      demanded h s key ==>
      le_key_read_at (sites pre u) space key u = le_key_read_at (sites h s) space key s) /\
    (!h i s pre bb u p suffix pred key op.
      le_occ_prefix C fn s0 h i s /\
      h = pre ++ PhiOcc bb u p :: suffix /\ pre <> [] /\
      u.vs_prev_bb = SOME pred /\
      FLOOKUP (unwrap_load_lattice (df_boundary NONE result pred)) key =
        SOME [op] /\ demanded pre u key ==>
      ?w. le_key_read_at (sites pre u) space key u = SOME w /\ eval_operand op u = SOME w)
End

Theorem le_lattice_witness_terminator:
  inst = EL n bb.bb_instructions /\ inst_wf inst /\
  is_terminator inst.inst_opcode /\ step_inst fuel C inst s = OK t /\
  ~t.vs_halted /\
  le_lattice_witness ctx (le_occ_site dfg fn) graph key gen operand a h s g mid ==>
  le_lattice_witness ctx (le_occ_site dfg fn) graph key gen operand a
    (h ++ [StepOcc bb n fuel s t]) t g (mid ++ [StepOcc bb n fuel s t])
Proof
  strip_tac >>
  qabbrev_tac `q = StepOcc bb n fuel s t` >>
  `le_occ_site dfg fn (h ++ [q]) t = le_occ_site dfg fn h s` by
    (fs[Abbr `q`] >> metis_tac[le_occ_site_terminator]) >>
  `le_occ_keeps ctx.lctx_addr_space a q /\ le_occ_writes q = {}` by
    (fs[Abbr `q`] >> metis_tac[le_occ_terminator_keeps]) >>
  `le_key_address_at (le_occ_site dfg fn h s) ctx.lctx_addr_space key t =
   le_key_address_at (le_occ_site dfg fn h s) ctx.lctx_addr_space key s` by
    (Cases_on `key` >> simp[le_key_address_at_def] >>
     metis_tac[le_terminator_operand]) >>
  fs[le_lattice_witness_def] >> gvs[]
QED

Theorem le_occ_predecessor_singleton_witness:
  wf_function fn /\ fn_inst_wf fn /\ le_configured_context ctx /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\ pre <> [] /\
  u.vs_prev_bb = SOME pred /\
  FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) pred)) key = SOME [op] /\
  (!front prev j t k.
    pre = front ++ [StepOcc prev t.vs_inst_idx k t u] /\
    le_occ_prefix C fn s0 front j t /\ is_terminator j.inst_opcode /\
    FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
      t.vs_current_bb t.vs_inst_idx)) key = SOME [op] ==>
    ?a g mid. le_lattice_witness ctx (le_occ_site dfg fn) dfg_empty key op op a front t g mid) ==>
  ?a g mid. le_lattice_witness ctx (le_occ_site dfg fn) dfg_empty key op op a pre u g mid
Proof
  strip_tac >>
  drule_all le_occ_prefix_phi_predecessor >> strip_tac >>
  `t.vs_current_bb = pred` by metis_tac[lookup_block_label, optionTheory.SOME_11] >>
  `FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) t.vs_current_bb))
    key = SOME [op]` by metis_tac[] >>
  drule_all le_occ_prefix_exit_singleton_lookup >> strip_tac >>
  qpat_x_assum `!front prev j t k. _`
    (qspecl_then [`front`, `prev`, `j`, `t`, `k`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `active_inst fn j t` by metis_tac[le_occ_prefix_active] >>
  `j = EL t.vs_inst_idx prev.bb_instructions` by
    metis_tac[le_active_inst_lookup, optionTheory.SOME_11] >>
  `inst_wf j` by (fs[fn_inst_wf_def, active_inst_def] >> metis_tac[MEM_EL]) >>
  qexistsl [`a`, `g`, `mid ++ [StepOcc prev t.vs_inst_idx k t u]`] >>
  fs[] >> irule le_lattice_witness_terminator >> simp[] >> metis_tac[]
QED

Theorem le_occ_latest_join_generation:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc join u p :: suffix) i s /\
  find_join_block (cfg_analyze fn) {} s.vs_current_bb = join.bb_label /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
    s.vs_current_bb s.vs_inst_idx)) key = SOME ops /\ 1 < LENGTH ops /\
  (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) ==>
  ?front bb n fuel x y mid gen.
    pre = front ++ StepOcc bb n fuel x y :: mid /\
    le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
    EVERY (le_retained_key_occ ctx fn key (\_. T)) (mid ++ PhiOcc join u p :: suffix)
Proof
  strip_tac >>
  drule_all le_occ_latest_join_multivalue_retention >> strip_tac >>
  drule le_occ_prefix_generation_suffix >>
  disch_then (qspecl_then [`ctx`, `key`, `ops`, `\_. T`] mp_tac) >>
  impl_tac >- (Cases_on `ops` >> gvs[]) >> strip_tac >>
  `~MEM (StepOcc bb n fuel u' t) (PhiOcc join u p :: suffix)` by
    (strip_tac >> first_x_assum drule >> simp[]) >>
  `pre' ++ [StepOcc bb n fuel u' t] ++ suffix' = pre ++ PhiOcc join u p :: suffix` by
    (PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> metis_tac[]) >>
  qpat_x_assum `pre' ++ [_] ++ suffix' = _` mp_tac >>
  PURE_ONCE_REWRITE_TAC[APPEND_EQ_APPEND_MID] >> strip_tac
  >- (qexistsl [`pre'`, `bb`, `n`, `fuel`, `u'`, `t`, `l`, `op`] >>
      PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> gvs[]) >>
  metis_tac[MEM_APPEND, MEM]
QED

Theorem le_occ_nonmemory_key_untracked:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\ FINITE R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok fn R /\
  le_configured_context ctx /\ ctx.lctx_addr_space <> AddrSp_Memory /\
  ctx.lctx_dfg = dfg_build_function fn /\ ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  le_occ_prefix C fn s0 h i s /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
    s.vs_current_bb s.vs_inst_idx)) key = SOME ops /\ ops <> [] ==>
  (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca = NONE
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  drule le_occ_prefix_generation_suffix >>
  disch_then (qspecl_then [`ctx`, `key`, `ops`, `\_. T`] mp_tac) >>
  simp[] >> strip_tac >>
  `MEM (StepOcc bb n fuel u t) h` by simp[] >>
  drule_all le_occ_step_static >> strip_tac >>
  `MEM (EL n bb.bb_instructions) (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `ctx` |-> `ctx`, `inst` |-> `EL n bb.bb_instructions`,
    `R` |-> `R`, `op` |-> `op`, `cfg` |-> `cfg_analyze fn`] le_nonmemory_generation_untracked) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, fs[non_mem_addr_ok_def]]) >>
  simp[]
QED

Theorem le_nonmemory_generated_range_kept:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ ssa_form fn /\ FINITE R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  (!inst v rest.
    MEM inst (fn_insts fn) /\ MEM inst.inst_opcode le_nonmemory_opcodes /\
    inst.inst_operands = Var v :: rest ==> v NOTIN pointer_derived_vars fn R) /\
  le_configured_context ctx /\ ctx.lctx_addr_space <> AddrSp_Memory /\
  ctx.lctx_dfg = dfg_build_function fn /\ ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  wf_alias_sets ctx.lctx_aliases /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_occ_prefix C fn s0 (pre ++ StepOcc bb n fuel u t :: mid) i s /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
  eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w /\
  EVERY (le_retained_key_occ ctx fn key accept) mid ==>
  (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca = NONE /\
  EVERY (le_occ_keeps ctx.lctx_addr_space (w2n w)) mid
Proof
  strip_tac >>
  `MEM (StepOcc bb n fuel u t) (pre ++ StepOcc bb n fuel u t :: mid)` by simp[] >>
  drule_all le_occ_step_static >> strip_tac >>
  `MEM (EL n bb.bb_instructions) (fn_insts fn)` by
    (metis_tac[MEM_fn_insts, EL_MEM]) >>
  `le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u` by
    metis_tac[le_occ_step_operands_valid] >>
  drule_all le_nonmemory_generation_untracked >> strip_tac >> simp[] >>
  drule_all le_configured_unrooted_generation_range >>
  disch_then (qspec_then `\_ : num. NONE : (num # num) option` assume_tac) >>
  simp[EVERY_MEM] >> qx_gen_tac `q` >> strip_tac >>
  reverse (namedCases_on `q` ["qb j k x y", "qb x y"])
  >- simp[le_occ_keeps_def] >>
  `MEM (StepOcc qb j k x y) (pre ++ StepOcc bb n fuel u t :: mid)` by simp[] >>
  `le_retained_key_occ ctx fn key accept (StepOcc qb j k x y)` by fs[EVERY_MEM] >>
  `MEM (EL j qb.bb_instructions) (fn_insts fn)` by
    (drule_all (Q.INST [`bb` |-> `qb`, `n` |-> `j`, `fuel` |-> `k`, `u` |-> `x`,
       `t` |-> `y`] le_occ_step_static) >> strip_tac >>
     metis_tac[MEM_fn_insts, EL_MEM]) >>
  `le_inst_operands_valid ctx.lctx_dfg (EL j qb.bb_instructions) x` by
    metis_tac[le_occ_step_operands_valid] >>
  drule_all le_occ_retained_transfer >> strip_tac >>
  match_mp_tac (Q.INST [`R` |-> `R`, `cfg` |-> `cfg_analyze fn`, `fn` |-> `fn`,
    `initial` |-> `df_at NONE (load_analyze ctx fn) qb.bb_label j`,
    `inst` |-> `EL j qb.bb_instructions`, `key` |-> `key`, `ops` |-> `ops`,
    `sites` |-> `\_ : num. NONE : (num # num) option`] le_nonmemory_retained_step_keeps) >>
  simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality le_unrooted_generator_key_address:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 h i s /\ MEM (StepOcc bb n fuel u t) h /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
  (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca = NONE /\
  eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w ==>
  le_key_address_at (sites : num -> (num # num) option) ctx.lctx_addr_space key t =
  SOME (w2n w)
Proof
  strip_tac >>
  `le_occ_valid C fn (StepOcc bb n fuel u t)` by metis_tac[le_occ_prefix_member] >>
  `step_inst fuel C (EL n bb.bb_instructions) u = OK t` by fs[le_occ_valid_def] >>
  `le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u` by
    metis_tac[le_occ_step_operands_valid] >>
  drule_all le_configured_unrooted_generation_range >>
  disch_then (qspec_then `sites` assume_tac) >>
  `!x. key = LK_Op (Var x) ==> ~MEM x (EL n bb.bb_instructions).inst_outputs` by
    (drule_all le_occ_step_static >> strip_tac >> metis_tac[le_generator_key_output_separate]) >>
  mp_tac (Q.INST [`sites` |-> `sites`, `inst` |-> `EL n bb.bb_instructions`,
    `s` |-> `u`, `op` |-> `gen`]
    le_configured_generation_address_at) >>
  impl_tac >- (simp[] >> metis_tac[load_key_to_memloc_def, optionTheory.SOME_11]) >>
  strip_tac >> gvs[wordsTheory.w2n_n2w, LESS_MOD]
QED

Theorem le_nonmemory_singleton_witness:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ ssa_form fn /\ FINITE R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  (!inst v rest.
    MEM inst (fn_insts fn) /\ MEM inst.inst_opcode le_nonmemory_opcodes /\
    inst.inst_operands = Var v :: rest ==> v NOTIN pointer_derived_vars fn R) /\
  le_configured_context ctx /\ ctx.lctx_addr_space <> AddrSp_Memory /\
  ctx.lctx_dfg = dfg_build_function fn /\ ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  wf_alias_sets ctx.lctx_aliases /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 h i s /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME [op] ==>
  ?a g mid. le_lattice_witness ctx
    (sites : le_occurrence list -> venom_state -> num -> (num # num) option)
    dfg_empty key op op a h s g mid
Proof
  strip_tac >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  match_mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `s0` |-> `s0`, `i` |-> `i`]
    le_occ_prefix_singleton_generator_witness) >> simp[] >>
  conj_tac >- metis_tac[le_occ_step_operands_valid] >>
  qx_genl_tac [`pre`, `bb`, `n`, `fuel`, `u`, `t`, `mid`] >> strip_tac >>
  qabbrev_tac `g = StepOcc bb n fuel u t` >>
  `MEM (StepOcc bb n fuel u t) h` by simp[] >>
  `le_occ_valid C fn (StepOcc bb n fuel u t)` by metis_tac[le_occ_prefix_member] >>
  `step_inst fuel C (EL n bb.bb_instructions) u = OK t` by fs[le_occ_valid_def] >>
  drule_all le_configured_generation_evaluates_address >> strip_tac >>
  `EVERY (le_retained_key_occ ctx fn key (\_. T)) mid` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     match_mp_tac (Q.INST [`C` |-> `C`, `h` |-> `h`, `s0` |-> `s0`, `i` |-> `i`,
       `op` |-> `op`, `s` |-> `s`] le_occ_singleton_retains_key) >>
     fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  `le_occ_prefix C fn s0 (pre ++ StepOcc bb n fuel u t :: mid) i s` by
    (qpat_assum `h = _` (fn eq =>
       qpat_assum `le_occ_prefix C fn s0 h i s` (mp_tac o REWRITE_RULE [eq])) >>
     qpat_assum `Abbrev (g = _)`
       (fn th => PURE_ONCE_REWRITE_TAC[REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  drule_all le_nonmemory_generated_range_kept >> strip_tac >>
  `le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u` by
    metis_tac[le_occ_step_operands_valid] >>
  drule_all le_configured_unrooted_generation_range >>
  disch_then (qspec_then `sites (pre ++ [g]) (le_occ_after g)` assume_tac) >>
  `!ml. key = LK_Loc ml ==>
    le_location_range (sites (pre ++ [g]) (le_occ_after g)) ml
      (w2n w) (addr_space_word_scale ctx.lctx_addr_space) /\ ml.ml_alloca = NONE` by
    (rpt strip_tac >> gvs[load_key_to_memloc_def]) >>
  `!x. key = LK_Op (Var x) ==> ~MEM x (EL n bb.bb_instructions).inst_outputs` by
    (drule_all le_occ_step_static >> strip_tac >> metis_tac[le_generator_key_output_separate]) >>
  qspec_then `sites (pre ++ [g]) (le_occ_after g)` mp_tac
    (Q.GEN `sites` (Q.INST [`inst` |-> `EL n bb.bb_instructions`, `s` |-> `u`]
      le_configured_generation_address_at)) >>
  impl_tac >- (simp[] >> metis_tac[optionTheory.SOME_11]) >>
  strip_tac >>
  `w2n w = a` by gvs[wordsTheory.w2n_n2w, LESS_MOD] >>
  `le_occ_post g = t` by simp[Abbr `g`, le_occ_post_def] >>
  simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (g = StepOcc bb n fuel u t)``)),
    le_key_address_at_occ_after] >>
  metis_tac[load_key_to_memloc_def, optionTheory.NOT_SOME_NONE, optionTheory.SOME_11]
QED

Theorem le_nonmemory_join_witness:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ ssa_form fn /\ FINITE R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  (!inst v rest.
    MEM inst (fn_insts fn) /\ MEM inst.inst_opcode le_nonmemory_opcodes /\
    inst.inst_operands = Var v :: rest ==> v NOTIN pointer_derived_vars fn R) /\
  le_configured_context ctx /\ ctx.lctx_addr_space <> AddrSp_Memory /\
  ctx.lctx_dfg = dfg_build_function fn /\ ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  wf_alias_sets ctx.lctx_aliases /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 h i s /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME ops /\
  1 < LENGTH ops /\ h = pre ++ PhiOcc join u p :: suffix /\
  join.bb_label = find_join_block (cfg_analyze fn) {} s.vs_current_bb /\
  (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) ==>
  ?a. le_key_address_at
        ((sites : le_occurrence list -> venom_state -> num -> (num # num) option) h s)
        ctx.lctx_addr_space key s = SOME a /\
      le_key_address_at (sites pre u) ctx.lctx_addr_space key u = SOME a /\
      a < dimword (:256) /\
      EVERY (le_occ_keeps ctx.lctx_addr_space a) (PhiOcc join u p :: suffix)
Proof
  strip_tac >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  `le_occ_prefix C fn s0 (pre ++ PhiOcc join u p :: suffix) i s` by metis_tac[] >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `pre` |-> `pre`, `s0` |-> `s0`,
    `i` |-> `i`, `p` |-> `p`, `ops` |-> `ops`, `ctx` |-> `ctx`]
    le_occ_latest_join_generation) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`front`, `bb`, `n`, `fuel`, `x`, `y`, `mid`, `gen`] strip_assume_tac) >>
  qabbrev_tac `g = StepOcc bb n fuel x y` >>
  `h = front ++ g :: (mid ++ PhiOcc join u p :: suffix)` by simp[Abbr `g`] >>
  `MEM (StepOcc bb n fuel x y) h` by
    (qpat_assum `h = front ++ _ :: _` SUBST1_TAC >> simp[Abbr `g`]) >>
  `le_occ_valid C fn (StepOcc bb n fuel x y)` by metis_tac[le_occ_prefix_member] >>
  `step_inst fuel C (EL n bb.bb_instructions) x = OK y` by fs[le_occ_valid_def] >>
  drule_all le_configured_generation_evaluates_address >> strip_tac >>
  `le_occ_prefix C fn s0 (front ++ StepOcc bb n fuel x y :: (mid ++ PhiOcc join u p :: suffix))
    i s` by metis_tac[markerTheory.Abbrev_def] >>
  drule_all le_nonmemory_generated_range_kept >> strip_tac >>
  `le_key_address_at (sites (front ++ [g]) (le_occ_after g)) ctx.lctx_addr_space key y =
    SOME (w2n w)` by
    (irule le_unrooted_generator_key_address >> metis_tac[]) >>
  `le_occ_post g = y` by simp[Abbr `g`, le_occ_post_def] >>
  `!v. key = LK_Op (Var v) ==>
    EVERY (\q. v NOTIN le_occ_writes q) (mid ++ PhiOcc join u p :: suffix)` by
    metis_tac[le_retained_key_suffix_no_write] >>
  mp_tac (Q.INST [`C` |-> `C`, `i` |-> `i`, `fn` |-> `fn`, `s0` |-> `s0`,
    `h` |-> `h`, `front` |-> `front`, `g` |-> `g`, `mid` |-> `mid`,
    `join` |-> `join`, `p` |-> `p`, `suffix` |-> `suffix`, `u` |-> `u`,
    `s` |-> `s`, `sites` |-> `sites`, `key` |-> `key`,
    `space` |-> `ctx.lctx_addr_space`, `a` |-> `w2n (w : 256 word)`]
    (INST_TYPE [alpha |-> ``:num``] le_occ_join_kept_key_address)) >>
  impl_tac >- (simp[le_key_address_at_occ_after] >> rpt strip_tac >>
               gvs[load_key_to_memloc_def]) >>
  strip_tac >> qexists_tac `w2n w` >>
  qpat_x_assum `pre = _` (fn th => PURE_REWRITE_TAC[th]) >>
  asm_rewrite_tac[wordsTheory.w2n_lt] >>
  fs[EVERY_APPEND]
QED

Theorem le_memory_retained_occ_keeps:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 h i s /\ MEM (StepOcc bb n fuel u t) h /\
  le_configured_context ctx /\ ctx.lctx_addr_space = AddrSp_Memory /\
  ctx.lctx_dfg = dfg_build_function fn /\ wf_alias_sets ctx.lctx_aliases /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_retained_key_occ ctx fn key accept (StepOcc bb n fuel u t) /\
  inst = EL n bb.bb_instructions /\
  rd = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key /\
  le_location_range sites rd a 32 /\
  (!ops w v aid delta off len.
    mem_write_ops inst = SOME ops /\ eval_operand ops.iao_ofst u = SOME w /\
    off = w2n w /\ MEM (off,len) (source_memory_write_ranges inst u) /\ 0 < len /\
    (ops.iao_ofst = Var v \/ normalize_operand ctx.lctx_dfg [] ops.iao_ofst = Var v) /\
    bp_ptr_from_op ctx.lctx_bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
    ~bp_may_include_untracked_root ctx.lctx_dfg ctx.lctx_bp [] v ==>
    ?b z. sites aid = SOME (b,z) /\ b <= off /\ off + len <= b + z /\
          (!d. delta = SOME d ==> off = b + d)) /\
  (!wk bid aid b z x l off len.
    (ctx.lctx_config.lc_store = SOME inst.inst_opcode /\
     wk = load_get_write_key ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory
       (normalize_operand ctx.lctx_dfg []) inst \/
     (is_copy_opcode inst.inst_opcode \/ inst.inst_opcode = EXTCODECOPY) /\
     wk = LK_Loc (bp_get_write_location ctx.lctx_dfg ctx.lctx_bp inst AddrSp_Memory)) /\
    key IN FDOM (load_invalidate ctx.lctx_dfg ctx.lctx_aliases ctx.lctx_bp AddrSp_Memory
      (unwrap_load_lattice
        (df_at NONE (load_analyze ctx fn) bb.bb_label n)) wk) /\
    MEM (off,len) (source_memory_write_ranges inst u) /\ 0 < len /\
    rd.ml_alloca = SOME (Allocation aid) /\
    (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory wk).ml_alloca =
      SOME (Allocation bid) /\ aid <> bid /\
    sites aid = SOME (b,z) /\ sites bid = SOME (x,l) /\ 0 < z /\ 0 < l ==>
    regions_disjoint (b,z) (x,l)) ==>
  le_occ_keeps AddrSp_Memory a (StepOcc bb n fuel u t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `le_inst_operands_valid ctx.lctx_dfg inst u` by
    metis_tac[le_occ_step_operands_valid] >>
  drule_all le_occ_retained_transfer >> strip_tac >>
  `inst_wf inst` by metis_tac[] >>
  match_mp_tac (Q.INST [`n` |-> `n`, `fuel` |-> `fuel`, `bb` |-> `bb`,
    `t` |-> `t`, `s` |-> `u`, `inst` |-> `inst`, `space` |-> `AddrSp_Memory`,
    `ctx` |-> `ctx`, `key` |-> `key`, `ops` |-> `ops`, `rd` |-> `rd`,
    `initial` |-> `df_at NONE (load_analyze ctx fn) bb.bb_label n`,
    `sites` |-> `sites`, `a` |-> `a`] le_configured_retained_step_keeps) >>
  rpt conj_tac >> ASM_REWRITE_TAC [] >>
  qx_genl_tac [`wk`, `off`, `len`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `0 < len` by decide_tac >>
  `MEM (off,len) (source_memory_write_ranges inst u)` by fs[le_space_write_ranges_def] >>
  qabbrev_tac `wr = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory wk` >>
  `le_location_range sites wr off len` by
    (mp_tac (Q.INST [`s` |-> `u`, `wr` |-> `wr`, `wk` |-> `wk`, `sites` |-> `sites`,
       `ctx` |-> `ctx`, `inst` |-> `inst`, `len` |-> `len`, `off` |-> `off`]
       le_memory_invalidation_write_range) >>
     gvs[Abbr `wr`] >> disch_then irule >> metis_tac[]) >>
  qexists_tac `wr` >>
  conj_tac >- simp[Abbr `wr`] >>
  conj_tac >- gvs[venomEffectsTheory.addr_space_word_scale_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qx_genl_tac [`aid`, `bid`, `x`, `z`, `y`, `w`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `0 < z /\ 0 < w` by
    (gvs[Abbr `wr`, le_location_range_def] >> decide_tac) >>
  gvs[Abbr `wr`] >> metis_tac[]
QED

Theorem le_frozen_point_key_var_source:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) bb.bb_label n))
    (LK_Op (Var v)) = SOME vs ==>
  MEM v (fn_all_vars fn)
Proof
  strip_tac >>
  qpat_assum `fn_reachable fn bb.bb_label` mp_tac >>
  pure_rewrite_tac[fn_reachable_def] >> strip_tac >>
  drule rtc_to_fn_path >> strip_tac >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  drule_at (Pat `FLOOKUP _ _ = SOME _`) le_static_path_presence_generation >>
  disch_then (qspec_then `path` mp_tac) >> impl_tac >- simp[] >>
  strip_tac
  >- (`MEM gb.bb_label path` by (asm_rewrite_tac[] >> irule EL_MEM >> decide_tac) >>
      `fn_reachable fn gb.bb_label` by
        (irule simplifyCfgDataflowTheory.entry_path_member_reachable >>
         qexistsl [`HD path`, `path`] >> simp[]) >>
      drule_all le_generator_key_variable_available >>
      simp[def_available_at_def] >> metis_tac[inst_output_in_fn_all_vars]) >>
  `MEM inst bb.bb_instructions` by metis_tac[MEM_TAKE] >>
  drule_all le_generator_key_variable_available >>
  simp[def_available_at_def] >> metis_tac[inst_output_in_fn_all_vars]
QED

Theorem le_frozen_generated_operand_root:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  h = pre ++ StepOcc bb n k u t :: mid /\ le_occ_prefix C fn s0 h i s /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ vs = visits ++ trace_rest /\
  LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
    (le_occ_visits h ++ [(i,s)]) visits /\ le_dyn_rooted fn vs /\
  le_transfer_generates ctx (EL n bb.bb_instructions) (LK_Op (Var v)) gen /\
  bp_ptr_from_op ctx.lctx_bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
  ~bp_may_include_untracked_root ctx.lctx_dfg ctx.lctx_bp [] v /\
  allocation_is_dynamic ctx.lctx_dfg (Allocation aid) ==>
  ?generation. FLOOKUP (FOLDL (le_occ_root_step fn) empty_roots pre).re_vars v =
    SOME (aid,generation)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `MEM (StepOcc bb n k u t) h` by simp[] >>
  `le_occ_valid C fn (StepOcc bb n k u t)` by metis_tac[le_occ_prefix_member] >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
    step_inst k C (EL n bb.bb_instructions) u = OK t` by fs[le_occ_valid_def] >>
  drule_all le_occ_step_static >> strip_tac >>
  `def_available_at fn bb (SOME (EL n bb.bb_instructions)) v` by
    (irule le_generator_key_variable_available >> simp[EL_MEM] >> metis_tac[]) >>
  mp_tac (Q.INST [`front` |-> `pre`, `prefix` |-> `visits`, `suffix` |-> `trace_rest`,
    `h` |-> `h`, `tail` |-> `mid`, `s` |-> `u`, `t` |-> `t`, `u` |-> `s`,
    `fuel` |-> `fuel`, `k` |-> `k`, `n` |-> `n`, `bb` |-> `bb`]
    le_occ_step_site_at_visit) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  drule_all le_configured_generation_evaluates_address >> strip_tac >>
  drule le_configured_generation_operand_key >> strip_tac >>
  `MEM (HD (EL n bb.bb_instructions).inst_operands) (EL n bb.bb_instructions).inst_operands` by
    fs[le_transfer_generates_def] >>
  `(EL n bb.bb_instructions).inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
  `!x. HD (EL n bb.bb_instructions).inst_operands = Var x ==>
    def_available_at fn bb (SOME (EL n bb.bb_instructions)) x` by
    (rpt strip_tac >> irule le_reachable_ssa_ordinary_available >>
     simp[EL_MEM] >> metis_tac[]) >>
  `eval_operand (Var v) u = SOME w` by
    (mp_tac (Q.INST [`C` |-> `C`, `s0` |-> `s0`, `es` |-> `pre`,
      `s` |-> `u`, `i` |-> `EL n bb.bb_instructions`, `bb` |-> `bb`,
      `op` |-> `HD (EL n bb.bb_instructions).inst_operands`, `visited` |-> `[]`]
      le_occ_available_normalize_eval) >>
     metis_tac[]) >>
  `lookup_var v u = SOME w` by fs[eval_operand_def] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `vs` |-> `vs`, `k` |-> `LENGTH (le_occ_visits pre)`,
    `s` |-> `u`, `inst` |-> `EL n bb.bb_instructions`, `bb` |-> `bb`,
    `bp` |-> `ctx.lctx_bp`, `dfg` |-> `ctx.lctx_dfg`, `v` |-> `v`, `off` |-> `delta`,
    `aid` |-> `aid`, `w` |-> `w`] le_dynamic_site_value_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  metis_tac[]
QED

Theorem le_frozen_operand_root_sites_stable:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  h = pre ++ StepOcc bb n k u t :: mid /\ le_occ_prefix C fn s0 h i s /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ vs = visits ++ trace_rest /\
  LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
    (le_occ_visits h ++ [(i,s)]) visits /\
  le_dyn_rooted fn vs /\ key = LK_Op (Var v) /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
    s.vs_current_bb s.vs_inst_idx)) key = SOME ops /\
  EVERY (\q. v NOTIN le_occ_writes q) mid /\
  bp_ptr_from_op ctx.lctx_bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
  ~bp_may_include_untracked_root ctx.lctx_dfg ctx.lctx_bp [] v /\
  allocation_is_dynamic ctx.lctx_dfg (Allocation aid) /\
  FLOOKUP (FOLDL (le_occ_root_step fn) empty_roots pre).re_vars v = SOME (aid,generation) ==>
  !m. LENGTH (le_occ_visits pre) <= m /\ m <= LENGTH (le_occ_visits h) ==>
    FLOOKUP (roots_at vs m).re_counts aid = SOME generation /\
    le_site_at ctx.lctx_dfg vs m aid =
      le_site_at ctx.lctx_dfg vs (LENGTH (le_occ_visits pre)) aid
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `MEM (StepOcc bb n k u t) h` by simp[] >>
  `le_occ_valid C fn (StepOcc bb n k u t)` by metis_tac[le_occ_prefix_member] >>
  drule_all le_occ_step_static >> strip_tac >>
  `def_available_at fn bb (SOME (EL n bb.bb_instructions)) v` by
    (irule le_generator_key_variable_available >> simp[EL_MEM] >> metis_tac[]) >>
  `v NOTIN le_occ_writes (StepOcc bb n k u t)` by
    (simp[le_occ_writes_def] >> metis_tac[le_generator_key_output_separate]) >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by fs[le_occ_valid_def] >>
  `?last. lookup_block s.vs_current_bb fn.fn_blocks = SOME last /\
     s.vs_inst_idx < LENGTH last.bb_instructions /\ EL s.vs_inst_idx last.bb_instructions = i` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup] >>
  pop_assum strip_assume_tac >>
  `MEM last fn.fn_blocks /\ fn_reachable fn last.bb_label /\ last.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_label, lookup_block_MEM, le_occ_prefix_reachable] >>
  `def_available_at fn last (SOME i) v` by
    (mp_tac (Q.INST [`ctx` |-> `ctx`, `bb` |-> `last`, `fn` |-> `fn`,
       `v` |-> `v`, `n` |-> `s.vs_inst_idx`, `vs` |-> `ops`]
       le_static_operand_key_available) >> gvs[]) >>
  mp_tac (Q.INST [`front` |-> `pre`, `prefix` |-> `visits`, `suffix` |-> `trace_rest`,
    `h` |-> `h`, `tail` |-> `mid`, `s` |-> `u`, `t` |-> `t`, `u` |-> `s`,
    `fuel` |-> `fuel`, `k` |-> `k`, `n` |-> `n`, `bb` |-> `bb`]
    le_occ_step_site_at_visit) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  mp_tac (Q.INST [`es` |-> `h`, `rest` |-> `[]`, `prefix` |-> `visits`,
    `suffix` |-> `trace_rest`] le_occ_prefix_roots_at_in_history) >>
  impl_tac >- (SIMP_TAC (srw_ss()) [] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `EVERY (le_occ_valid C fn) (StepOcc bb n k u t :: mid)` by
    (qpat_assum `le_occ_prefix C fn s0 h i s` (mp_tac o MATCH_MP le_occ_prefix_valid) >>
     simp[EVERY_APPEND]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `v` |-> `v`,
    `vs` |-> `vs`, `k` |-> `LENGTH (le_occ_visits pre)`,
    `j` |-> `LENGTH (le_occ_visits h)`, `h` |-> `pre`,
    `mid` |-> `StepOcc bb n k u t :: mid`, `env` |-> `FOLDL (le_occ_root_step fn) empty_roots pre`,
    `u` |-> `u`, `t` |-> `s`, `inst` |-> `EL n bb.bb_instructions`, `inst'` |-> `i`,
    `bb` |-> `bb`, `bb'` |-> `last`, `n` |-> `generation`, `aid` |-> `aid`,
    `delta` |-> `delta`, `bp` |-> `ctx.lctx_bp`, `dfg` |-> `ctx.lctx_dfg`]
    le_dyn_retained_operand_sites) >>
  impl_tac >- (simp[] >> rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[LESS_EQ_TRANS]]) >>
  strip_tac >>
  `LENGTH (le_occ_visits pre) <= LENGTH (le_occ_visits h)` by decide_tac >>
  qpat_assum `!m. _ ==> _` (qspecl_then [`LENGTH (le_occ_visits pre)`] mp_tac) >>
  qpat_x_assum `!m. _ ==> _` (qspecl_then [`m`] mp_tac) >>
  simp[le_site_at_def]
QED

Theorem le_frozen_location_root_sites_stable:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  h = pre ++ StepOcc bb n k u t :: mid /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ vs = visits ++ trace_rest /\
  LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
    (le_occ_visits h ++ [(i,s)]) visits /\
  key = LK_Loc ml /\ ml.ml_alloca = SOME (Allocation aid) /\
  allocation_is_dynamic ctx.lctx_dfg (Allocation aid) /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key producer_value /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
    s.vs_current_bb s.vs_inst_idx)) key = SOME ops /\
  EVERY (le_retained_key_occ ctx fn key accept) mid ==>
  !m. LENGTH (le_occ_visits pre) <= m /\ m <= LENGTH (le_occ_visits h) ==>
    FLOOKUP (roots_at vs m).re_counts aid =
      FLOOKUP (roots_at vs (LENGTH (le_occ_visits pre))).re_counts aid /\
    le_site_at ctx.lctx_dfg vs m aid =
      le_site_at ctx.lctx_dfg vs (LENGTH (le_occ_visits pre)) aid
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
    ((le_occ_visits pre ++ [(EL n bb.bb_instructions,u)]) ++
     le_occ_visits mid ++ [(i,s)]) visits` by
    (qpat_x_assum `LIST_REL _ _ visits` mp_tac >>
     qpat_assum `h = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     PURE_REWRITE_TAC [o2HistoryTraceBridgeTheory.le_occ_visits_append,
       o2HistoryTraceBridgeTheory.le_occ_visits_def, GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  `key IN FDOM (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
    s.vs_current_bb s.vs_inst_idx))` by fs[FLOOKUP_DEF, AllCaseEqs()] >>
  `!b j c x y value. MEM (StepOcc b j c x y) mid ==>
    ~le_transfer_generates ctx (EL j b.bb_instructions) key value` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     `le_retained_key_occ ctx fn key accept (StepOcc b j c x y)` by metis_tac[] >>
     fs[le_retained_key_occ_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `ctx` |-> `ctx`, `vs` |-> `vs`,
    `s` |-> `s0`, `X` |-> `C`, `fuel` |-> `fuel`, `prefix` |-> `visits`,
    `suffix` |-> `trace_rest`, `pre` |-> `pre`, `gen` |-> `EL n bb.bb_instructions`,
    `u` |-> `u`, `mid` |-> `mid`, `inst` |-> `i`, `t` |-> `s`,
    `key` |-> `key`, `ml` |-> `ml`, `aid` |-> `aid`, `op` |-> `producer_value`]
    le_table_root_sites_stable_from_generator) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qx_gen_tac `m` >> strip_tac >>
  `LENGTH (le_occ_visits h) = SUC (LENGTH (le_occ_visits pre)) + LENGTH (le_occ_visits mid)` by
    simp[o2HistoryTraceBridgeTheory.le_occ_visits_append, o2HistoryTraceBridgeTheory.le_occ_visits_def] >>
  first_x_assum (qspec_then `m` mp_tac) >> simp[] >> strip_tac >>
  `allocation_is_dynamic (dfg_build_function fn) (Allocation aid)` by metis_tac[] >>
  qpat_assum `allocation_is_dynamic (dfg_build_function fn) _`
    (fn th => PURE_REWRITE_TAC [le_site_at_def, th, ASSUME ``ctx.lctx_dfg = dfg_build_function fn``]) >>
  qpat_assum `vs = visits ++ trace_rest` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `!n. _ /\ _` (fn th => SIMP_TAC bool_ss [th])
QED

Theorem le_frozen_key_root_sites_stable:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  h = pre ++ StepOcc bb n k u t :: mid /\ le_occ_prefix C fn s0 h i s /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ vs = visits ++ trace_rest /\
  LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
    (le_occ_visits h ++ [(i,s)]) visits /\ le_dyn_rooted fn vs /\
  (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca =
    SOME (Allocation aid) /\ allocation_is_dynamic ctx.lctx_dfg (Allocation aid) /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
    s.vs_current_bb s.vs_inst_idx)) key = SOME ops /\
  EVERY (le_retained_key_occ ctx fn key accept) mid ==>
  !m. LENGTH (le_occ_visits pre) <= m /\ m <= LENGTH (le_occ_visits h) ==>
    FLOOKUP (roots_at vs m).re_counts aid =
      FLOOKUP (roots_at vs (LENGTH (le_occ_visits pre))).re_counts aid /\
    le_site_at ctx.lctx_dfg vs m aid =
      le_site_at ctx.lctx_dfg vs (LENGTH (le_occ_visits pre)) aid
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  namedCases_on `key` ["addr", "ml"]
  >- (qpat_x_assum `(load_key_to_memloc _ _ _ _).ml_alloca = _`
        (mp_tac o REWRITE_RULE [load_key_to_memloc_def]) >>
      disch_then (strip_assume_tac o MATCH_MP le_operand_memloc_allocation) >>
      qpat_x_assum `addr = Var v` SUBST_ALL_TAC >>
      `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
      assume_tac (MATCH_MP (Q.INST [`ctx` |-> `ctx`] le_analyze_accumulating_fixpoint)
        (ASSUME ``wf_function fn``)) >>
      `EVERY (\q. v NOTIN le_occ_writes q) mid` by
        (mp_tac (Q.INST [`key` |-> `LK_Op (Var v)`, `pre` |-> `pre`,
          `g` |-> `StepOcc bb n k u t`, `mid` |-> `mid`, `ctx` |-> `ctx`]
          le_retained_key_suffix_no_write) >>
         impl_tac >- metis_tac[] >> simp[]) >>
      drule_all le_frozen_generated_operand_root >> strip_tac >>
      mp_tac (Q.INST [`key` |-> `LK_Op (Var v)`, `delta` |-> `off`]
        le_frozen_operand_root_sites_stable) >>
      impl_tac >- (SIMP_TAC bool_ss [] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >> qx_gen_tac `m` >> strip_tac >>
      `LENGTH (le_occ_visits pre) <= LENGTH (le_occ_visits h)` by decide_tac >>
      first_assum (qspecl_then [`LENGTH (le_occ_visits pre)`] assume_tac) >>
      first_x_assum (qspec_then `m` mp_tac) >> simp[]) >>
  qpat_x_assum `(load_key_to_memloc _ _ _ _).ml_alloca = _`
    (assume_tac o REWRITE_RULE [load_key_to_memloc_def]) >>
  mp_tac (Q.INST [`key` |-> `LK_Loc ml`, `producer_value` |-> `gen`]
    le_frozen_location_root_sites_stable) >>
  impl_tac >- (SIMP_TAC bool_ss [] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

Theorem le_occ_retained_location_range:
  le_occ_chain (le_occ_after g) mid s /\ EVERY (le_occ_valid C fn) mid /\
  le_location_range (le_occ_site dfg fn (pre ++ [g]) (le_occ_after g)) ml a len /\
  (!aid. ml.ml_alloca = SOME (Allocation aid) /\ allocation_is_dynamic dfg (Allocation aid) ==>
     le_occ_site dfg fn (pre ++ g :: mid) s aid =
     le_occ_site dfg fn (pre ++ [g]) (le_occ_after g) aid) ==>
  le_location_range (le_occ_site dfg fn (pre ++ g :: mid) s) ml a len /\
  (!aid. ml.ml_alloca = SOME (Allocation aid) ==>
    le_occ_site dfg fn (pre ++ g :: mid) s aid =
    le_occ_site dfg fn (pre ++ [g]) (le_occ_after g) aid)
Proof
  strip_tac >>
  Cases_on `ml.ml_alloca` >> gvs[le_location_range_def] >>
  rename1 `ml.ml_alloca = SOME alloc` >> Cases_on `alloc` >>
  rename1 `ml.ml_alloca = SOME (Allocation aid)` >>
  fs[] >> strip_tac >>
  `le_occ_site dfg fn (pre ++ g :: mid) s aid = SOME (b,z)` by
    (Cases_on `allocation_is_dynamic dfg (Allocation aid)` >- metis_tac[] >>
     fs[le_occ_site_def] >> metis_tac[le_occ_chain_static_site_preserved]) >>
  simp[]
QED

Theorem le_frozen_key_range_at_prefix:
  wf_function fn /\ fn_entry_state fn s0 /\ le_configured_context ctx /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\
  g = StepOcc bb n k u t /\ h = pre ++ g :: mid /\ mid = past ++ rest /\
  le_occ_prefix C fn s0 h i s /\ le_occ_prefix C fn s0 (pre ++ g :: past) j x /\
  LENGTH (le_occ_visits h) < LENGTH vs /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
  ml = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key /\
  le_location_range (le_occ_site ctx.lctx_dfg fn (pre ++ [g]) (le_occ_after g)) ml a len /\
  (!aid m. ml.ml_alloca = SOME (Allocation aid) /\
    allocation_is_dynamic ctx.lctx_dfg (Allocation aid) /\
    LENGTH (le_occ_visits pre) <= m /\ m <= LENGTH (le_occ_visits h) ==>
    le_site_at ctx.lctx_dfg vs m aid =
      le_site_at ctx.lctx_dfg vs (LENGTH (le_occ_visits pre)) aid) ==>
  le_location_range (le_occ_site ctx.lctx_dfg fn (pre ++ g :: past) x) ml a len /\
  (!aid. ml.ml_alloca = SOME (Allocation aid) ==>
    le_occ_site ctx.lctx_dfg fn (pre ++ g :: past) x aid =
      le_occ_site ctx.lctx_dfg fn (pre ++ [g]) (le_occ_after g) aid)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH (le_occ_visits pre) <= LENGTH (le_occ_visits (pre ++ g :: past)) /\
   LENGTH (le_occ_visits (pre ++ g :: past)) <= LENGTH (le_occ_visits h)` by
    simp[o2HistoryTraceBridgeTheory.le_occ_visits_append, o2HistoryTraceBridgeTheory.le_occ_visits_def] >>
  `le_occ_prefix C fn s0 pre (EL n bb.bb_instructions) u` by
    metis_tac[le_occ_prefix_step_split] >>
  `MEM g h` by simp[] >>
  `le_occ_valid C fn g` by metis_tac[le_occ_prefix_member] >>
  `step_inst k C (EL n bb.bb_instructions) u = OK t` by gvs[le_occ_valid_def] >>
  `le_occ_site ctx.lctx_dfg fn (pre ++ [g]) (le_occ_after g) =
    le_occ_site ctx.lctx_dfg fn (pre ++ [g]) t` by
    rw[FUN_EQ_THM, le_occ_after_def, le_occ_site_def] >>
  `le_occ_site ctx.lctx_dfg fn (pre ++ [g]) t = le_occ_site ctx.lctx_dfg fn pre u` by
    metis_tac[le_occ_site_generator] >>
  `LENGTH (le_occ_visits pre) < LENGTH vs /\
   LENGTH (le_occ_visits (pre ++ g :: past)) < LENGTH vs` by decide_tac >>
  `le_occ_site ctx.lctx_dfg fn pre u = le_site_at ctx.lctx_dfg vs (LENGTH (le_occ_visits pre))` by
    (mp_tac (Q.INST [`es` |-> `pre`, `i` |-> `EL n bb.bb_instructions`, `s` |-> `u`]
      le_occ_prefix_trace_roots_at) >> impl_tac >- simp[] >>
     metis_tac[le_occ_site_at_visit]) >>
  `le_occ_site ctx.lctx_dfg fn (pre ++ g :: past) x =
    le_site_at ctx.lctx_dfg vs (LENGTH (le_occ_visits (pre ++ g :: past)))` by
    (mp_tac (Q.INST [`es` |-> `pre ++ g :: past`, `i` |-> `j`, `s` |-> `x`]
      le_occ_prefix_trace_roots_at) >> impl_tac >- simp[] >>
     metis_tac[le_occ_site_at_visit]) >>
  `le_occ_chain (le_occ_after g) past x /\ EVERY (le_occ_valid C fn) past` by
    metis_tac[le_occ_prefix_chain, le_occ_chain_append, le_occ_chain_def,
      le_occ_prefix_valid, EVERY_APPEND, EVERY_DEF] >>
  mp_tac (Q.INST [`mid` |-> `past`, `s` |-> `x`, `dfg` |-> `ctx.lctx_dfg`]
    le_occ_retained_location_range) >>
  impl_tac >- metis_tac[] >> simp[]
QED

Theorem le_frozen_join_location_sites:
  wf_function fn /\ fn_entry_state fn s0 /\ le_configured_context ctx /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\
  g = StepOcc bb n k u t /\ h = pre ++ PhiOcc join p v :: suffix /\
  pre = front ++ g :: mid /\ le_occ_prefix C fn s0 h i s /\
  LENGTH (le_occ_visits h) < LENGTH vs /\
  le_transfer_generates ctx (EL n bb.bb_instructions) (LK_Loc ml) gen /\
  ml.ml_alloca = SOME (Allocation aid) /\
  le_location_range (le_occ_site ctx.lctx_dfg fn (front ++ [g]) (le_occ_after g)) ml a len /\
  (!m. allocation_is_dynamic ctx.lctx_dfg (Allocation aid) /\
    LENGTH (le_occ_visits front) <= m /\ m <= LENGTH (le_occ_visits h) ==>
    le_site_at ctx.lctx_dfg vs m aid =
      le_site_at ctx.lctx_dfg vs (LENGTH (le_occ_visits front)) aid) ==>
  le_occ_site ctx.lctx_dfg fn h s aid =
    le_occ_site ctx.lctx_dfg fn (front ++ [g]) (le_occ_after g) aid /\
  le_occ_site ctx.lctx_dfg fn pre p aid =
    le_occ_site ctx.lctx_dfg fn (front ++ [g]) (le_occ_after g) aid
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `allocation_is_dynamic ctx.lctx_dfg (Allocation aid)`
  >- suspend "dynamic" >>
  `?b z. le_occ_site ctx.lctx_dfg fn (front ++ [g]) (le_occ_after g) aid = SOME (b,z)` by
    (qpat_x_assum `le_location_range _ _ _ _` mp_tac >>
     simp[le_location_range_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `h = front ++ g :: (mid ++ PhiOcc join p v :: suffix)` by simp[] >>
  `le_occ_site ctx.lctx_dfg fn h s aid = SOME (b,z)` by
    metis_tac[le_occ_prefix_static_site_preserved] >>
  asm_rewrite_tac[] >>
  `le_occ_chain (le_occ_after g) mid p /\ EVERY (le_occ_valid C fn) mid` by
    (qpat_assum `le_occ_prefix C fn s0 h i s`
       (fn th => mp_tac (MATCH_MP le_occ_prefix_chain th) >>
                 mp_tac (MATCH_MP le_occ_prefix_valid th)) >>
     simp[le_occ_chain_append, le_occ_chain_def, le_occ_pre_def] >> metis_tac[]) >>
  fs[le_occ_site_def] >>
  metis_tac[le_occ_chain_static_site_preserved]
QED

Resume le_frozen_join_location_sites[dynamic]:
  `le_occ_prefix C fn s0 front (EL n bb.bb_instructions) u` by
    metis_tac[le_occ_prefix_step_split, APPEND_ASSOC, APPEND] >>
  `le_occ_valid C fn g` by
    (irule le_occ_prefix_member >> qexistsl [`h`, `i`, `s`, `s0`] >> simp[]) >>
  `step_inst k C (EL n bb.bb_instructions) u = OK t` by gvs[le_occ_valid_def] >>
  `le_occ_site ctx.lctx_dfg fn (front ++ [g]) (le_occ_after g) =
    le_occ_site ctx.lctx_dfg fn (front ++ [g]) t` by
    rw[FUN_EQ_THM, le_occ_after_def, le_occ_site_def] >>
  `le_occ_site ctx.lctx_dfg fn (front ++ [g]) t = le_occ_site ctx.lctx_dfg fn front u` by
    metis_tac[le_occ_site_generator] >>
  `LENGTH (le_occ_visits front) <= LENGTH (le_occ_visits pre) /\
   LENGTH (le_occ_visits pre) <= LENGTH (le_occ_visits h)` by
    simp[o2HistoryTraceBridgeTheory.le_occ_visits_append, o2HistoryTraceBridgeTheory.le_occ_visits_def] >>
  `LENGTH (le_occ_visits front) < LENGTH vs` by decide_tac >>
  `le_occ_site ctx.lctx_dfg fn front u = le_site_at ctx.lctx_dfg vs (LENGTH (le_occ_visits front))` by
    (drule_all (Q.INST [`es` |-> `front`, `i` |-> `EL n bb.bb_instructions`, `s` |-> `u`]
       le_occ_prefix_trace_roots_at) >> metis_tac[le_occ_site_at_visit]) >>
  `le_occ_site ctx.lctx_dfg fn h s = le_site_at ctx.lctx_dfg vs (LENGTH (le_occ_visits h))` by
    (mp_tac (Q.INST [`es` |-> `h`, `i` |-> `i`, `s` |-> `s`]
       le_occ_prefix_trace_roots_at) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     metis_tac[le_occ_site_at_visit]) >>
  mp_tac (Q.INST [`dfg` |-> `ctx.lctx_dfg`, `bb` |-> `join`, `u` |-> `p`, `p` |-> `v`]
    le_occ_phi_site_at_visit) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `LENGTH (le_occ_visits front) <= LENGTH (le_occ_visits h)` by decide_tac >>
  conj_tac
  >- (qpat_assum `!m. _ ==> _` (qspec_then `LENGTH (le_occ_visits h)` mp_tac) >>
      impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, decide_tac]) >>
      metis_tac[]) >>
  qpat_assum `!m. _ ==> _` (qspec_then `LENGTH (le_occ_visits pre)` mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  metis_tac[]
QED
Finalise le_frozen_join_location_sites

Theorem le_occ_memory_generated_word:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 h i s /\ g = StepOcc bb n fuel u t /\ h = pre ++ g :: mid /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_addr_space = AddrSp_Memory /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
  ml = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key /\
  (!w v aid delta.
    eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w /\
    (HD (EL n bb.bb_instructions).inst_operands = Var v \/
     normalize_operand ctx.lctx_dfg [] (HD (EL n bb.bb_instructions).inst_operands) = Var v) /\
    ml = operand_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory (Var v) /\
    bp_ptr_from_op ctx.lctx_bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
    ~bp_may_include_untracked_root ctx.lctx_dfg ctx.lctx_bp [] v ==>
    ?b z. le_occ_site ctx.lctx_dfg fn pre u aid = SOME (b,z) /\
          b <= w2n w /\ w2n w + 32 <= b + z /\
          (!d. delta = SOME d ==> w2n w = b + d)) ==>
  ?w. eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w /\
      le_location_range (le_occ_site ctx.lctx_dfg fn (pre ++ [g]) (le_occ_after g)) ml (w2n w) 32 /\
      le_key_address_at (le_occ_site ctx.lctx_dfg fn (pre ++ [g]) (le_occ_after g))
        AddrSp_Memory key (le_occ_after g) = SOME (w2n w)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM (StepOcc bb n fuel u t) h` by (PURE_ASM_REWRITE_TAC [] >> simp[]) >>
  `le_occ_valid C fn (StepOcc bb n fuel u t)` by metis_tac[le_occ_prefix_member] >>
  `step_inst fuel C (EL n bb.bb_instructions) u = OK t` by fs[le_occ_valid_def] >>
  drule_all le_configured_generation_evaluates_address >> strip_tac >>
  `le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u` by
    metis_tac[le_occ_step_operands_valid] >>
  `le_location_range (le_occ_site ctx.lctx_dfg fn pre u) ml (w2n w) 32` by
    (mp_tac (Q.INST [`ctx` |-> `ctx`, `inst` |-> `EL n bb.bb_instructions`, `op` |-> `gen`,
       `key` |-> `key`, `w` |-> `w`, `s` |-> `u`, `sites` |-> `le_occ_site ctx.lctx_dfg fn pre u`]
       le_configured_generation_location_range) >>
     PURE_REWRITE_TAC [ASSUME ``ctx.lctx_addr_space = AddrSp_Memory``,
       venomEffectsTheory.addr_space_word_scale_def, GSYM (ASSUME
         ``ml = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key``)] >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
     simp[]) >>
  `le_occ_site ctx.lctx_dfg fn (pre ++ [g]) (le_occ_after g) =
    le_occ_site ctx.lctx_dfg fn (pre ++ [g]) t` by
    rw[FUN_EQ_THM, le_occ_after_def, le_occ_site_def] >>
  `le_occ_site ctx.lctx_dfg fn (pre ++ [g]) t =
    le_occ_site ctx.lctx_dfg fn pre u` by metis_tac[le_occ_site_generator] >>
  `!x. key = LK_Op (Var x) ==> ~MEM x (EL n bb.bb_instructions).inst_outputs` by
    (drule_all le_occ_step_static >> strip_tac >> metis_tac[le_generator_key_output_separate]) >>
  qexists_tac `w` >> asm_rewrite_tac [] >>
  `le_key_address_at (le_occ_site ctx.lctx_dfg fn pre u) AddrSp_Memory key t =
      SOME (w2n w)` by
    (mp_tac (Q.INST [`ctx` |-> `ctx`, `inst` |-> `EL n bb.bb_instructions`, `op` |-> `gen`,
       `key` |-> `key`, `s` |-> `u`, `sites` |-> `le_occ_site ctx.lctx_dfg fn pre u`]
       le_configured_generation_address_at) >>
     PURE_REWRITE_TAC [ASSUME ``ctx.lctx_addr_space = AddrSp_Memory``,
       venomEffectsTheory.addr_space_word_scale_def] >>
     impl_tac >- (simp[] >> metis_tac[load_key_to_memloc_def]) >>
     strip_tac >> gvs[wordsTheory.w2n_n2w, LESS_MOD]) >>
  `le_occ_post g = t` by simp[le_occ_post_def] >>
  metis_tac[le_key_address_at_occ_after]
QED

Theorem le_occ_memory_key_access:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ le_sites_ok C fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ ctx.lctx_addr_space = AddrSp_Memory /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ le_dyn_rooted fn vs /\
  le_occ_prefix C fn s0 es inst s /\ k = LENGTH (le_occ_visits es) /\ k < LENGTH vs /\
  ~mem_check_exempt fn inst s /\ le_transfer_generates ctx inst key gen /\
  ops.iao_ofst = HD inst.inst_operands /\ eval_operand ops.iao_ofst s = SOME w /\
  (mem_read_ops inst = SOME ops /\ MEM (w2n w,32) (source_memory_read_ranges inst s) \/
   mem_write_ops inst = SOME ops /\ MEM (w2n w,32) (source_memory_write_ranges inst s)) /\
  ml = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key ==>
  le_key_demanded ctx vs k key /\
  le_location_range (le_occ_site ctx.lctx_dfg fn es s) ml (w2n w) 32
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`i` |-> `inst`] le_occ_prefix_trace_roots_at) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >> strip_tac >>
  `le_occ_site ctx.lctx_dfg fn es s = le_site_at ctx.lctx_dfg vs k` by
    metis_tac[le_occ_site_at_visit] >>
  `!v aid delta.
    (ops.iao_ofst = Var v \/ normalize_operand ctx.lctx_dfg [] ops.iao_ofst = Var v) /\
    bp_ptr_from_op ctx.lctx_bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
    ~bp_may_include_untracked_root ctx.lctx_dfg ctx.lctx_bp [] v ==>
    (?b z. le_site_at ctx.lctx_dfg vs k aid = SOME (b,z) /\ b <= w2n w /\ w2n w + 32 <= b + z /\
       (!d. delta = SOME d ==> w2n w = b + d)) /\
    (allocation_is_dynamic ctx.lctx_dfg (Allocation aid) ==>
      ?n. FLOOKUP (roots_at vs k).re_counts aid = SOME n /\
          gen_access (roots_at vs k) (EL k vs) (aid,n) (w2n w,32))` by suspend "geometry" >>
  conj_tac >- suspend "demand" >>
  `le_inst_operands_valid ctx.lctx_dfg inst s` by
    (simp[le_inst_operands_valid_def, EVERY_MEM] >> rpt strip_tac >>
     `frame_reach C fn s0 inst s` by metis_tac[le_occ_prefix_forget] >>
     `inst.inst_opcode <> PHI` by
       (fs[le_transfer_generates_def] >>
        imp_res_tac le_configured_load_opcode >> imp_res_tac le_configured_store_opcode >> gvs[]) >>
     metis_tac[le_frame_use_chain_valid, fn_entry_state_def]) >>
  mp_tac (Q.INST [`op` |-> `gen`, `sites` |-> `le_occ_site ctx.lctx_dfg fn es s`]
    le_configured_generation_location_range) >>
  PURE_REWRITE_TAC [ASSUME ``ctx.lctx_addr_space = AddrSp_Memory``,
    venomEffectsTheory.addr_space_word_scale_def, GSYM (ASSUME
      ``ml = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key``)] >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  simp[]
QED

Resume le_occ_memory_key_access[geometry]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`dfg` |-> `ctx.lctx_dfg`, `bp` |-> `ctx.lctx_bp`, `len` |-> `32`]
    le_original_memory_access_geometry) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[], decide_tac]) >>
  Cases_on `allocation_is_dynamic ctx.lctx_dfg (Allocation aid)` >> simp[]
QED

Resume le_occ_memory_key_access[demand]:
  `ml = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key` by simp[] >>
  PURE_REWRITE_TAC [le_key_demanded_def, GSYM (ASSUME
    ``ml = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key``)] >>
  Cases_on `ml.ml_alloca` >> simp[] >>
  rename1 `ml.ml_alloca = SOME alloc` >> Cases_on `alloc` >>
  rename1 `ml.ml_alloca = SOME (Allocation aid)` >>
  SIMP_TAC (srw_ss()) [] >> strip_tac >>
  `(load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca =
    SOME (Allocation aid)` by metis_tac[] >>
  drule_all le_configured_generation_allocated_address >>
  disch_then (qx_choosel_then [`v`, `delta`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!v aid delta. _ ==> _` (qspecl_then [`v`, `aid`, `delta`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `EL k vs = (e,fn,inst,s)` by metis_tac[] >>
  `~visit_exempt (EL k vs)` by
    (qpat_assum `EL k vs = (_,fn,inst,s)` (fn th => PURE_REWRITE_TAC [th, visit_exempt_def]) >>
     first_assum ACCEPT_TAC) >>
  metis_tac[LESS_EQ_REFL]
QED
Finalise le_occ_memory_key_access

Theorem le_occ_memory_key_demand:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ le_sites_ok C fn s0 /\
  FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\ (inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ ctx.lctx_addr_space = AddrSp_Memory /\
  le_occ_prefix C fn s0 es inst s /\ EVERY (le_occ_nonexempt fn) es /\
  ~mem_check_exempt fn inst s /\ le_transfer_generates ctx inst key gen /\
  ops.iao_ofst = HD inst.inst_operands /\ eval_operand ops.iao_ofst s = SOME w /\
  (mem_read_ops inst = SOME ops /\ MEM (w2n w,32) (source_memory_read_ranges inst s) \/
   mem_write_ops inst = SOME ops /\ MEM (w2n w,32) (source_memory_write_ranges inst s)) ==>
  (?fuel vs. vs = frame_visits [] (trace_function fuel C fn s0) /\
    LENGTH (le_occ_visits es) < LENGTH vs /\
    le_key_demanded ctx vs (LENGTH (le_occ_visits es)) key /\
    (!j. j < LENGTH (le_occ_visits es) ==> ~visit_exempt (EL j vs))) /\
  le_location_range (le_occ_site ctx.lctx_dfg fn es s)
    (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key) (w2n w) 32
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all o2HistoryTraceBridgeTheory.le_occ_prefix_trace_visits >>
  disch_then (qx_choosel_then [`fuel`, `visits`, `rest`] (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `vs = frame_visits [] (trace_function fuel C fn s0)` >>
  `LENGTH (le_occ_visits es) < LENGTH vs` by
    (drule LIST_REL_LENGTH >> simp[] >> decide_tac) >>
  `le_dyn_rooted fn vs` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `s` |-> `s0`] le_dyn_rooted_trace) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`fuel`, `C`] mp_tac) >>
     simp[Abbr `vs`] >> metis_tac[loadElimDynArithTheory.le_dyn_arith_ok_from_affine]) >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `s0` |-> `s0`, `es` |-> `es`,
    `k` |-> `LENGTH (le_occ_visits es)`, `gen` |-> `gen`, `vs` |-> `vs`,
    `fuel` |-> `fuel`, `ops` |-> `ops`,
    `ml` |-> `load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key`]
    le_occ_memory_key_access) >>
  impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC, simp[Abbr `vs`]]) >>
  strip_tac >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`fuel`, `vs`] >> conj_tac >- simp[Abbr `vs`] >>
  asm_rewrite_tac[] >>
  match_mp_tac (Q.INST [`vs` |-> `vs`, `pre` |-> `visits`, `rest` |-> `rest`,
    `later` |-> `[(inst,s)]`, `fn` |-> `fn`] le_occ_trace_nonexempt) >>
  fs[]
QED

Theorem le_occ_memory_generated_geometry:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ le_sites_ok C fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ ctx.lctx_addr_space = AddrSp_Memory /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ le_dyn_rooted fn vs /\
  h = pre ++ StepOcc bb n k u t :: mid /\ le_occ_prefix C fn s0 h i s /\
  LENGTH (le_occ_visits h) < LENGTH vs /\ EVERY (le_occ_nonexempt fn) h /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
  ml = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key ==>
  (!aid. ml.ml_alloca = SOME (Allocation aid) /\
    ~allocation_is_dynamic ctx.lctx_dfg (Allocation aid) ==> aid IN le_static_ids fn) /\
  ?w. eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w /\
      le_location_range (le_occ_site ctx.lctx_dfg fn (pre ++ [StepOcc bb n k u t])
        (le_occ_after (StepOcc bb n k u t))) ml (w2n w) 32 /\
      le_key_address_at (le_occ_site ctx.lctx_dfg fn (pre ++ [StepOcc bb n k u t])
        (le_occ_after (StepOcc bb n k u t))) AddrSp_Memory key
        (le_occ_after (StepOcc bb n k u t)) = SOME (w2n w)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `inst = EL n bb.bb_instructions` >>
  `MEM (StepOcc bb n k u t) h` by simp[] >>
  `le_occ_valid C fn (StepOcc bb n k u t)` by metis_tac[le_occ_prefix_member] >>
  `step_inst k C inst u = OK t` by fs[le_occ_valid_def, Abbr `inst`] >>
  `~mem_check_exempt fn inst u` by
    (qpat_assum `EVERY (le_occ_nonexempt fn) h`
       (qspec_then `StepOcc bb n k u t` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[le_occ_nonexempt_def, Abbr `inst`]) >>
  `le_occ_prefix C fn s0 pre inst u` by metis_tac[le_occ_prefix_step_split, markerTheory.Abbrev_def] >>
  `LENGTH (le_occ_visits pre) < LENGTH vs` by
    (qpat_x_assum `LENGTH (le_occ_visits h) < LENGTH vs` mp_tac >>
     simp[o2HistoryTraceBridgeTheory.le_occ_visits_append, o2HistoryTraceBridgeTheory.le_occ_visits_def]) >>
  mp_tac (Q.INST [`es` |-> `pre`, `i` |-> `inst`, `s` |-> `u`] le_occ_prefix_trace_roots_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `le_occ_site ctx.lctx_dfg fn pre u =
    le_site_at ctx.lctx_dfg vs (LENGTH (le_occ_visits pre))` by metis_tac[le_occ_site_at_visit] >>
  `le_transfer_generates ctx inst key gen` by simp[Abbr `inst`] >>
  `!w v aid delta.
    eval_operand (HD inst.inst_operands) u = SOME w /\
    (HD inst.inst_operands = Var v \/ normalize_operand ctx.lctx_dfg [] (HD inst.inst_operands) = Var v) /\
    bp_ptr_from_op ctx.lctx_bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
    ~bp_may_include_untracked_root ctx.lctx_dfg ctx.lctx_bp [] v ==>
    (~allocation_is_dynamic ctx.lctx_dfg (Allocation aid) ==> aid IN le_static_ids fn) /\
    ?b z. le_occ_site ctx.lctx_dfg fn pre u aid = SOME (b,z) /\
          b <= w2n w /\ w2n w + 32 <= b + z /\ (!d. delta = SOME d ==> w2n w = b + d)` by
    suspend "access" >>
  conj_tac
  >- (rpt strip_tac >>
      `(load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca =
        SOME (Allocation aid)` by metis_tac[] >>
      drule_all le_configured_generation_allocated_address >> strip_tac >>
      drule_all le_configured_generation_evaluates_address >> strip_tac >> metis_tac[]) >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  mp_tac (Q.INST [`g` |-> `StepOcc bb n k u t`, `fuel` |-> `k`] le_occ_memory_generated_word) >>
  qpat_assum `Abbrev (inst = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC,
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      qpat_x_assum `!w v aid delta. _` (qspecl_then [`w`, `v`, `aid`, `delta`] mp_tac) >>
      simp[Abbr `inst`]]) >>
  simp[]
QED

Resume le_occ_memory_generated_geometry[access]:
  qx_genl_tac [`w`, `v`, `aid`, `delta`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all le_configured_memory_generation_range >>
  disch_then (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?ops. _` (qx_choose_then `ops` strip_assume_tac) >>
  FIRST [
    mp_tac (Q.INST [`es` |-> `pre`, `k` |-> `LENGTH (le_occ_visits pre)`, `len` |-> `32`,
      `s` |-> `u`, `dfg` |-> `ctx.lctx_dfg`, `bp` |-> `ctx.lctx_bp`, `ops` |-> `ops`]
      le_original_memory_access_geometry) >>
    impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
      qpat_assum `ops.iao_ofst = _` (fn th => PURE_REWRITE_TAC [th]) >> metis_tac[],
      simp[] >> metis_tac[]]) >>
    Cases_on `allocation_is_dynamic ctx.lctx_dfg (Allocation aid)` >>
    ASM_SIMP_TAC bool_ss [] >> metis_tac[]]
QED
Finalise le_occ_memory_generated_geometry

Theorem le_occ_memory_retained_geometry:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ le_sites_ok C fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ ctx.lctx_addr_space = AddrSp_Memory /\
  wf_alias_sets ctx.lctx_aliases /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ le_dyn_rooted fn vs /\
  h = pre ++ StepOcc bb n k u t :: tail /\ le_occ_prefix C fn s0 h i s /\
  LENGTH (le_occ_visits h) < LENGTH vs /\ EVERY (le_occ_nonexempt fn) h /\
  le_retained_key_occ ctx fn key accept (StepOcc bb n k u t) /\
  le_key_demanded ctx vs (LENGTH (le_occ_visits pre)) key /\
  rd = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key /\
  (!aid. rd.ml_alloca = SOME (Allocation aid) /\
    ~allocation_is_dynamic ctx.lctx_dfg (Allocation aid) ==> aid IN le_static_ids fn) /\
  le_location_range (le_occ_site ctx.lctx_dfg fn pre u) rd a 32 ==>
  le_occ_keeps AddrSp_Memory a (StepOcc bb n k u t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `inst = EL n bb.bb_instructions` >>
  qabbrev_tac `idx = LENGTH (le_occ_visits pre)` >>
  `MEM (StepOcc bb n k u t) h` by simp[] >>
  `le_occ_valid C fn (StepOcc bb n k u t)` by metis_tac[le_occ_prefix_member] >>
  `inst_wf inst` by (drule_all le_occ_step_wf >> simp[Abbr `inst`]) >>
  `~mem_check_exempt fn inst u` by
    (qpat_assum `EVERY (le_occ_nonexempt fn) h`
       (qspec_then `StepOcc bb n k u t` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[le_occ_nonexempt_def, Abbr `inst`]) >>
  `le_occ_prefix C fn s0 pre inst u` by metis_tac[le_occ_prefix_step_split, markerTheory.Abbrev_def] >>
  `idx < LENGTH vs` by
    (qpat_x_assum `LENGTH (le_occ_visits h) < LENGTH vs` mp_tac >>
     simp[Abbr `idx`, o2HistoryTraceBridgeTheory.le_occ_visits_append, o2HistoryTraceBridgeTheory.le_occ_visits_def]) >>
  mp_tac (Q.INST [`es` |-> `pre`, `i` |-> `inst`, `s` |-> `u`] le_occ_prefix_trace_roots_at) >>
  qpat_assum `Abbrev (idx = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `le_occ_site ctx.lctx_dfg fn pre u = le_site_at ctx.lctx_dfg vs idx` by
    metis_tac[le_occ_site_at_visit] >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  assume_tac (MATCH_MP (Q.INST [`ctx` |-> `ctx`] le_analyze_accumulating_fixpoint)
    (ASSUME ``wf_function fn``)) >>
  mp_tac (Q.INST [`fuel` |-> `k`, `sites` |-> `le_site_at ctx.lctx_dfg vs idx`]
    le_memory_retained_occ_keeps) >>
  impl_tac >- suspend "retention" >>
  simp[]
QED

Resume le_occ_memory_retained_geometry[retention]:
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- simp[Abbr `inst`]
  >- metis_tac[]
  >- suspend "write_range" >>
  suspend "separation"
QED

Resume le_occ_memory_retained_geometry[write_range]:
  qx_genl_tac [`ops`, `w`, `v`, `aid`, `delta`, `off`, `len`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`k` |-> `idx`, `es` |-> `pre`, `s` |-> `u`, `dfg` |-> `ctx.lctx_dfg`,
    `bp` |-> `ctx.lctx_bp`, `len` |-> `len`] le_original_memory_access_geometry) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  metis_tac[]
QED

Resume le_occ_memory_retained_geometry[separation]:
  qx_genl_tac [`wk`, `bid`, `aid`, `b`, `z`, `x`, `l`, `off`, `len`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (Q.INST [`s` |-> `u`, `aid` |-> `bid`] le_memory_invalidation_allocated_write) >>
  disch_then (qx_choosel_then [`wr_ops`, `w`, `v`, `delta`] (map_every assume_tac o CONJUNCTS)) >>
  mp_tac (Q.INST [`k` |-> `idx`, `es` |-> `pre`, `s` |-> `u`, `dfg` |-> `ctx.lctx_dfg`,
    `bp` |-> `ctx.lctx_bp`, `aid` |-> `bid`, `ops` |-> `wr_ops`, `len` |-> `len`]
    le_original_memory_access_geometry) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC) assume_tac) >>
  `dyn_sep vs /\ le_static_sites_ok fn vs idx` by
    (qpat_x_assum `le_sites_ok _ _ _` (qspec_then `fuel` mp_tac o REWRITE_RULE [le_sites_ok_def]) >>
     SIMP_TAC bool_ss [LET_THM] >> BETA_TAC >>
     qpat_assum `vs = _` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >> metis_tac[]) >>
  mp_tac (Q.INST [`dfg` |-> `ctx.lctx_dfg`, `k` |-> `idx`, `a` |-> `b`, `b` |-> `x`, `w` |-> `l`]
    le_demanded_sites_disjoint) >>
  impl_tac >- suspend "demand" >>
  simp[]
QED

Resume le_occ_memory_retained_geometry[demand]:
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qx_gen_tac `id` >> disch_then (DISJ_CASES_THEN SUBST_ALL_TAC)
  >- (Cases_on `allocation_is_dynamic ctx.lctx_dfg (Allocation aid)`
      >- (`le_key_demanded ctx vs idx key` by fs[Abbr `idx`] >>
          qpat_x_assum `le_key_demanded ctx vs idx key` mp_tac >>
          PURE_REWRITE_TAC [le_key_demanded_def] >>
          `(load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca =
            SOME (Allocation aid)` by metis_tac[] >>
          simp[] >> metis_tac[gen_demanded_def]) >>
      metis_tac[]) >>
  Cases_on `allocation_is_dynamic ctx.lctx_dfg (Allocation bid)` >>
  gvs[] >> metis_tac[gen_demanded_def, LESS_EQ_REFL]
QED
Finalise le_occ_memory_retained_geometry

Theorem le_occ_memory_generated_range_kept:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ le_sites_ok C fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ ctx.lctx_addr_space = AddrSp_Memory /\
  wf_alias_sets ctx.lctx_aliases /\ le_dyn_rooted fn vs /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ vs = visits ++ trace_rest /\
  LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
    (le_occ_visits h ++ [(i,s)]) visits /\
  g = StepOcc bb n k u t /\ h = pre ++ g :: mid /\ le_occ_prefix C fn s0 h i s /\
  EVERY (le_occ_nonexempt fn) h /\ le_key_demanded ctx vs (LENGTH (le_occ_visits h)) key /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
    s.vs_current_bb s.vs_inst_idx)) key = SOME ops /\
  EVERY (le_retained_key_occ ctx fn key accept) mid /\
  ml = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key ==>
  ?w. eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w /\
      le_location_range (le_occ_site ctx.lctx_dfg fn (pre ++ [g]) (le_occ_after g)) ml (w2n w) 32 /\
      le_key_address_at (le_occ_site ctx.lctx_dfg fn (pre ++ [g]) (le_occ_after g))
        AddrSp_Memory key (le_occ_after g) = SOME (w2n w) /\
      EVERY (le_occ_keeps AddrSp_Memory (w2n w)) mid /\
      (!aid. ml.ml_alloca = SOME (Allocation aid) ==>
        le_occ_site ctx.lctx_dfg fn h s aid =
          le_occ_site ctx.lctx_dfg fn (pre ++ [g]) (le_occ_after g) aid) /\
      (!aid m. ml.ml_alloca = SOME (Allocation aid) /\
        allocation_is_dynamic ctx.lctx_dfg (Allocation aid) /\
        LENGTH (le_occ_visits pre) <= m /\ m <= LENGTH (le_occ_visits h) ==>
        FLOOKUP (roots_at vs m).re_counts aid =
          FLOOKUP (roots_at vs (LENGTH (le_occ_visits pre))).re_counts aid /\
        le_site_at ctx.lctx_dfg vs m aid =
          le_site_at ctx.lctx_dfg vs (LENGTH (le_occ_visits pre)) aid)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH visits = SUC (LENGTH (le_occ_visits h))` by
    (drule LIST_REL_LENGTH >> simp[]) >>
  `LENGTH (le_occ_visits h) < LENGTH vs` by simp[] >>
  `h = pre ++ StepOcc bb n k u t :: mid` by simp[] >>
  mp_tac (Q.INST [`vs` |-> `vs`, `fuel` |-> `fuel`] le_occ_memory_generated_geometry) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qx_choose_then `w` (map_every assume_tac o CONJUNCTS))) >>
  `le_location_range (le_occ_site ctx.lctx_dfg fn (pre ++ [g]) (le_occ_after g)) ml (w2n w) 32 /\
   le_key_address_at (le_occ_site ctx.lctx_dfg fn (pre ++ [g]) (le_occ_after g))
     AddrSp_Memory key (le_occ_after g) = SOME (w2n w)` by metis_tac[] >>
  `!aid m. ml.ml_alloca = SOME (Allocation aid) /\
    allocation_is_dynamic ctx.lctx_dfg (Allocation aid) /\
    LENGTH (le_occ_visits pre) <= m /\ m <= LENGTH (le_occ_visits h) ==>
    FLOOKUP (roots_at vs m).re_counts aid =
      FLOOKUP (roots_at vs (LENGTH (le_occ_visits pre))).re_counts aid /\
    le_site_at ctx.lctx_dfg vs m aid =
      le_site_at ctx.lctx_dfg vs (LENGTH (le_occ_visits pre)) aid` by suspend "stability" >>
  `!past rest j x. mid = past ++ rest /\ le_occ_prefix C fn s0 (pre ++ g :: past) j x ==>
     le_location_range (le_occ_site ctx.lctx_dfg fn (pre ++ g :: past) x) ml (w2n w) 32 /\
     (!aid. ml.ml_alloca = SOME (Allocation aid) ==>
       le_occ_site ctx.lctx_dfg fn (pre ++ g :: past) x aid =
       le_occ_site ctx.lctx_dfg fn (pre ++ [g]) (le_occ_after g) aid)` by suspend "range" >>
  qexists_tac `w` >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- suspend "keep"
  >- (qpat_x_assum `!past rest j x. _` (qspecl_then [`mid`, `[]`, `i`, `s`] mp_tac) >>
      SIMP_TAC bool_ss [APPEND_NIL] >> metis_tac[]) >>
  metis_tac[]
QED

Resume le_occ_memory_generated_range_kept[stability]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`aid` |-> `aid`] le_frozen_key_root_sites_stable) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then (qspec_then `m` mp_tac) >>
  ASM_SIMP_TAC bool_ss []
QED

Resume le_occ_memory_generated_range_kept[range]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`len` |-> `32`, `a` |-> `w2n (w : 256 word)`] le_frozen_key_range_at_prefix) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  simp[]
QED

Resume le_occ_memory_generated_range_kept[keep]:
  simp[EVERY_MEM] >> qx_gen_tac `q` >> strip_tac >>
  namedCases_on `q` ["wb wn wk wu wt", "pb pu pt"]
  >- suspend "write" >>
  simp[le_occ_keeps_def]
QED

Resume le_occ_memory_generated_range_kept[write]:
  drule (iffLR MEM_SPLIT) >> disch_then (qx_choosel_then [`past`, `tail`] assume_tac) >>
  qabbrev_tac `earlier = pre ++ g :: past` >>
  `h = earlier ++ StepOcc wb wn wk wu wt :: tail` by simp[Abbr `earlier`] >>
  `le_occ_prefix C fn s0 earlier (EL wn wb.bb_instructions) wu` by
    metis_tac[le_occ_prefix_step_split] >>
  `le_retained_key_occ ctx fn key accept (StepOcc wb wn wk wu wt)` by fs[EVERY_MEM] >>
  `le_location_range (le_occ_site ctx.lctx_dfg fn earlier wu) ml (w2n w) 32` by
    (qpat_assum `!past rest j x. _`
       (qspecl_then [`past`, `StepOcc wb wn wk wu wt :: tail`, `EL wn wb.bb_instructions`, `wu`] mp_tac) >>
     impl_tac >- metis_tac[markerTheory.Abbrev_def] >> simp[Abbr `earlier`]) >>
  `LENGTH (le_occ_visits pre) <= LENGTH (le_occ_visits earlier) /\
   LENGTH (le_occ_visits earlier) <= LENGTH (le_occ_visits h) /\
   LENGTH (le_occ_visits pre) <= LENGTH (le_occ_visits h)` by
    simp[Abbr `earlier`, o2HistoryTraceBridgeTheory.le_occ_visits_append, o2HistoryTraceBridgeTheory.le_occ_visits_def] >>
  `le_key_demanded ctx vs (LENGTH (le_occ_visits earlier)) key` by
    suspend "earlier_demand" >>
  mp_tac (Q.INST [`pre` |-> `earlier`, `bb` |-> `wb`, `n` |-> `wn`, `k` |-> `wk`,
    `u` |-> `wu`, `t` |-> `wt`, `rd` |-> `ml`, `a` |-> `w2n (w : 256 word)`]
    le_occ_memory_retained_geometry) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Resume le_occ_memory_generated_range_kept[earlier_demand]:
  irule le_key_demanded_earlier_dynamic >>
  qexists_tac `LENGTH (le_occ_visits h)` >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qx_gen_tac `aid` >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ml.ml_alloca = SOME (Allocation aid)` by metis_tac[] >>
  qpat_assum `!aid m. _ ==> FLOOKUP _ _ = _ /\ _` (fn th =>
    map_every (fn fact => mp_tac fact >>
      impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
      disch_then (assume_tac o CONJUNCT1))
      [Q.SPECL [`aid`, `LENGTH (le_occ_visits earlier)`] th,
       Q.SPECL [`aid`, `LENGTH (le_occ_visits h)`] th]) >>
  metis_tac[]
QED
Finalise le_occ_memory_generated_range_kept

Theorem le_memory_singleton_witness:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ le_sites_ok C fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ ctx.lctx_addr_space = AddrSp_Memory /\
  wf_alias_sets ctx.lctx_aliases /\ le_dyn_rooted fn vs /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ vs = visits ++ trace_rest /\
  LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
    (le_occ_visits h ++ [(i,s)]) visits /\
  le_occ_prefix C fn s0 h i s /\ EVERY (le_occ_nonexempt fn) h /\
  le_key_demanded ctx vs (LENGTH (le_occ_visits h)) key /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME [op] ==>
  ?a g mid. le_lattice_witness ctx (le_occ_site ctx.lctx_dfg fn)
    dfg_empty key op op a h s g mid
Proof
  strip_tac >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  match_mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `s0` |-> `s0`, `i` |-> `i`]
    le_occ_prefix_singleton_generator_witness) >> simp[] >>
  conj_tac >- metis_tac[le_occ_step_operands_valid] >>
  qx_genl_tac [`pre`, `bb`, `n`, `k`, `u`, `t`, `mid`] >> strip_tac >>
  `EVERY (le_retained_key_occ ctx fn key (\_. T)) mid` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     match_mp_tac (Q.INST [`C` |-> `C`, `h` |-> `h`, `s0` |-> `s0`, `i` |-> `i`,
       `op` |-> `op`, `s` |-> `s`] le_occ_singleton_retains_key) >>
     fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `s0` |-> `s0`, `i` |-> `i`,
    `s` |-> `s`, `h` |-> `h`, `pre` |-> `pre`, `mid` |-> `mid`,
    `g` |-> `StepOcc bb n k u t`, `gen` |-> `op`, `ops` |-> `[op]`,
    `vs` |-> `vs`, `fuel` |-> `fuel`, `accept` |-> `\_. T`,
    `ml` |-> `load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key`]
    le_occ_memory_generated_range_kept) >>
  impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC, simp[]]) >>
  disch_then (qx_choose_then `w` (map_every assume_tac o CONJUNCTS)) >>
  `addr_space_word_scale ctx.lctx_addr_space = 32` by simp[venomEffectsTheory.addr_space_word_scale_def] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (gvs[load_key_to_memloc_def] >> metis_tac[optionTheory.SOME_11])
  >- gvs[load_key_to_memloc_def] >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem le_memory_join_witness:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ le_sites_ok C fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ ctx.lctx_addr_space = AddrSp_Memory /\
  wf_alias_sets ctx.lctx_aliases /\ le_dyn_rooted fn vs /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ vs = visits ++ trace_rest /\
  LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
    (le_occ_visits h ++ [(i,s)]) visits /\
  le_occ_prefix C fn s0 h i s /\ EVERY (le_occ_nonexempt fn) h /\
  le_key_demanded ctx vs (LENGTH (le_occ_visits h)) key /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME ops /\
  1 < LENGTH ops /\ h = pre ++ PhiOcc join u p :: suffix /\
  join.bb_label = find_join_block (cfg_analyze fn) {} s.vs_current_bb /\
  (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) ==>
  le_key_demanded ctx vs (LENGTH (le_occ_visits pre)) key /\
  ?a. le_key_address_at (le_occ_site ctx.lctx_dfg fn h s) AddrSp_Memory key s = SOME a /\
      le_key_address_at (le_occ_site ctx.lctx_dfg fn pre u) AddrSp_Memory key u = SOME a /\
      a < dimword (:256) /\
      EVERY (le_occ_keeps AddrSp_Memory a) (PhiOcc join u p :: suffix)
Proof
  strip_tac >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `LENGTH visits = SUC (LENGTH (le_occ_visits h))` by
    (drule LIST_REL_LENGTH >> simp[]) >>
  `LENGTH (le_occ_visits h) < LENGTH vs` by simp[] >>
  `le_occ_prefix C fn s0 (pre ++ PhiOcc join u p :: suffix) i s` by metis_tac[] >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `pre` |-> `pre`, `s0` |-> `s0`,
    `i` |-> `i`, `p` |-> `p`, `ops` |-> `ops`, `ctx` |-> `ctx`]
    le_occ_latest_join_generation) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`front`, `bb`, `n`, `k`, `x`, `y`, `mid`, `gen`] strip_assume_tac) >>
  qabbrev_tac `g = StepOcc bb n k x y` >>
  qabbrev_tac `ml = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key` >>
  `h = front ++ g :: (mid ++ PhiOcc join u p :: suffix)` by simp[Abbr `g`] >>
  mp_tac (Q.INST [`pre` |-> `front`, `mid` |-> `mid ++ PhiOcc join u p :: suffix`,
    `u` |-> `x`, `t` |-> `y`,  `accept` |-> `\_. T`, `vs` |-> `vs`, `fuel` |-> `fuel`]
    le_occ_memory_generated_range_kept) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[Abbr `g`, Abbr `ml`]]) >>
  disch_then (qx_choose_then `w` (map_every assume_tac o CONJUNCTS)) >>
  conj_tac >- suspend "demand" >>
  `!v. key = LK_Op (Var v) ==>
    EVERY (\q. v NOTIN le_occ_writes q) (mid ++ PhiOcc join u p :: suffix)` by
    metis_tac[le_retained_key_suffix_no_write] >>
  mp_tac (Q.INST [`C` |-> `C`, `i` |-> `i`, `fn` |-> `fn`, `s0` |-> `s0`,
    `h` |-> `h`, `front` |-> `front`, `g` |-> `g`, `mid` |-> `mid`,
    `join` |-> `join`, `p` |-> `p`, `suffix` |-> `suffix`, `u` |-> `u`,
    `s` |-> `s`, `sites` |-> `le_occ_site ctx.lctx_dfg fn`, `key` |-> `key`,
    `space` |-> `AddrSp_Memory`, `a` |-> `w2n (w : 256 word)`]
    (INST_TYPE [alpha |-> ``:num``] le_occ_join_kept_key_address)) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- metis_tac[markerTheory.Abbrev_def] >>
      suspend "location") >>
  strip_tac >> qexists_tac `w2n w` >>
  `pre = front ++ g :: mid` by metis_tac[markerTheory.Abbrev_def] >>
  qpat_x_assum `pre = front ++ g :: mid` (fn th => PURE_REWRITE_TAC[th]) >>
  asm_rewrite_tac[wordsTheory.w2n_lt] >>
  fs[EVERY_APPEND]
QED

Resume le_memory_join_witness[location]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ml' = ml` by fs[Abbr `ml`, load_key_to_memloc_def] >>
  mp_tac (Q.INST [`vs` |-> `vs`, `fuel` |-> `fuel`, `u` |-> `x`, `t` |-> `y`,
    `p` |-> `u`, `v` |-> `p`, `a` |-> `w2n (w : 256 word)`, `len` |-> `32`]
    le_frozen_join_location_sites) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]) >>
  metis_tac[markerTheory.Abbrev_def]
QED
Resume le_memory_join_witness[demand]:
  `LENGTH (le_occ_visits front) <= LENGTH (le_occ_visits pre) /\
   LENGTH (le_occ_visits pre) <= LENGTH (le_occ_visits h) /\
   LENGTH (le_occ_visits front) <= LENGTH (le_occ_visits h)` by
    simp[Abbr `g`, o2HistoryTraceBridgeTheory.le_occ_visits_append, o2HistoryTraceBridgeTheory.le_occ_visits_def] >>
  mp_tac (Q.INST [`k` |-> `LENGTH (le_occ_visits pre)`,
    `j` |-> `LENGTH (le_occ_visits h)`] le_key_demanded_earlier_dynamic) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qx_gen_tac `aid` >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `ml.ml_alloca = SOME (Allocation aid)` by metis_tac[markerTheory.Abbrev_def] >>
      qpat_assum `!aid m. _ ==> FLOOKUP _ _ = _ /\ _` (fn th =>
        map_every (fn fact => mp_tac fact >>
          impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, ACCEPT_TAC (Q.SPEC `LENGTH (le_occ_visits h)` LESS_EQ_REFL)]) >>
          disch_then (assume_tac o CONJUNCT1))
          [Q.SPECL [`aid`, `LENGTH (le_occ_visits pre)`] th,
           Q.SPECL [`aid`, `LENGTH (le_occ_visits h)`] th]) >>
      metis_tac[]) >>
  simp[]
QED

Finalise le_memory_join_witness

Theorem le_memory_predecessor_witness:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ le_sites_ok C fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ ctx.lctx_addr_space = AddrSp_Memory /\
  wf_alias_sets ctx.lctx_aliases /\ le_dyn_rooted fn vs /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ vs = visits ++ trace_rest /\
  LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
    (le_occ_visits h ++ [(i,s)]) visits /\
  le_occ_prefix C fn s0 h i s /\ EVERY (le_occ_nonexempt fn) pre /\
  h = pre ++ PhiOcc bb u p :: suffix /\ pre <> [] /\ u.vs_prev_bb = SOME pred /\
  le_key_demanded ctx vs (LENGTH (le_occ_visits pre)) key /\
  FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) pred)) key = SOME [op] ==>
  ?a g mid. le_lattice_witness ctx (le_occ_site ctx.lctx_dfg fn)
    dfg_empty key op op a pre u g mid
Proof
  strip_tac >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `LENGTH visits = SUC (LENGTH (le_occ_visits h))` by
    (drule LIST_REL_LENGTH >> simp[]) >>
  `LENGTH (le_occ_visits h) < LENGTH vs` by simp[] >>
  `le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s` by metis_tac[] >>
  mp_tac (Q.INST [`dfg` |-> `ctx.lctx_dfg`, `i` |-> `i`, `s` |-> `s`,
    `C` |-> `C`, `fn` |-> `fn`, `s0` |-> `s0`]
    le_occ_predecessor_singleton_witness) >>
  impl_tac >- suspend "predecessor" >>
  simp[]
QED

Resume le_memory_predecessor_witness[predecessor]:
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qx_genl_tac [`front`, `prev`, `j`, `t`, `k`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM (StepOcc prev t.vs_inst_idx k t u) h` by simp[] >>
  `le_occ_valid C fn (StepOcc prev t.vs_inst_idx k t u)` by
    metis_tac[le_occ_prefix_member] >>
  `lookup_block t.vs_current_bb fn.fn_blocks = SOME prev` by
    fs[le_occ_valid_def] >>
  `j = EL t.vs_inst_idx prev.bb_instructions` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11] >>
  `le_occ_visits h ++ [(i,s)] =
    (le_occ_visits front ++ [(j,t)]) ++ le_occ_visits suffix ++ [(i,s)]` by
    simp[o2HistoryTraceBridgeTheory.le_occ_visits_append, o2HistoryTraceBridgeTheory.le_occ_visits_def] >>
  `?before after.
    vs = before ++ after /\
    LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
      (le_occ_visits front ++ [(j,t)]) before` by suspend "split" >>
  `LENGTH before = SUC (LENGTH (le_occ_visits front))` by
    (qpat_assum `LIST_REL _ (le_occ_visits front ++ _) _` (mp_tac o MATCH_MP LIST_REL_LENGTH) >> simp[]) >>
  `LENGTH (le_occ_visits front) < LENGTH vs` by simp[] >>
  `EVERY (le_occ_nonexempt fn) front` by fs[EVERY_APPEND] >>
  `le_key_demanded ctx vs (LENGTH (le_occ_visits front)) key` by suspend "demand" >>
  mp_tac (Q.INST [`fuel` |-> `fuel`, `vs` |-> `vs`, `visits` |-> `before`,
    `trace_rest` |-> `after`, `h` |-> `front`, `i` |-> `j`, `s` |-> `t`]
    le_memory_singleton_witness) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Resume le_memory_predecessor_witness[split]:
  qpat_assum `le_occ_visits h ++ _ = _` (fn eq =>
    qpat_assum `LIST_REL _ (le_occ_visits h ++ _) visits` (mp_tac o REWRITE_RULE [eq])) >>
  SIMP_TAC (srw_ss()) [LIST_REL_SPLIT1, PULL_EXISTS] >>
  metis_tac[APPEND_ASSOC]
QED

Resume le_memory_predecessor_witness[demand]:
  mp_tac (Q.INST [`es` |-> `front`, `i` |-> `j`, `s` |-> `t`]
    le_occ_prefix_trace_roots_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  mp_tac (Q.INST [`dfg` |-> `ctx.lctx_dfg`] le_occ_phi_site_at_visit) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `(roots_at vs (LENGTH (le_occ_visits pre))).re_counts =
    (roots_at vs (LENGTH (le_occ_visits front))).re_counts` by
    (mp_tac (Q.INST [`n` |-> `t.vs_inst_idx`, `bb` |-> `prev`, `fuel` |-> `k`,
       `s` |-> `t`, `t` |-> `u`, `h` |-> `front`, `R` |-> `empty_roots`]
       le_occ_terminator_counts) >> metis_tac[]) >>
  `LENGTH (le_occ_visits front) <= LENGTH (le_occ_visits pre)` by
    simp[o2HistoryTraceBridgeTheory.le_occ_visits_append, o2HistoryTraceBridgeTheory.le_occ_visits_def] >>
  irule le_key_demanded_earlier >>
  qexists_tac `LENGTH (le_occ_visits pre)` >>
  simp[]
QED
Finalise le_memory_predecessor_witness

Theorem le_memory_singleton_operand_no_allocation:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  le_configured_context ctx /\ ctx.lctx_config = memory_config /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  FINITE R /\
  (!inst out rest.
     MEM inst (fn_insts fn) /\
     (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
      inst.inst_opcode = BUMP) /\
     inst.inst_outputs = out::rest ==> out IN R) /\
  (!inst a v.
     MEM inst (fn_insts fn) /\ inst.inst_opcode = MSTORE /\
     inst.inst_operands = [a; Var v] ==>
     v NOTIN pointer_derived_vars fn R) /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\ n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) bb.bb_label n)) key =
    SOME [Var v] ==>
  !aid off. ~MEM (Ptr (Allocation aid) off) (bp_get_ptrs ctx.lctx_bp v)
Proof
  strip_tac >>
  qpat_assum `fn_reachable fn bb.bb_label` mp_tac >>
  pure_rewrite_tac[fn_reachable_def] >> strip_tac >>
  drule rtc_to_fn_path >> strip_tac >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  `?gen. MEM gen (fn_insts fn) /\ le_transfer_generates ctx gen key (Var v)` by
    (drule_at (Pat `FLOOKUP _ _ = SOME _`) le_static_path_member_generation >>
     disch_then (qspec_then `path` mp_tac) >> impl_tac >- simp[] >>
     simp[] >> metis_tac[MEM_fn_insts, MEM_TAKE]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `le_transfer_generates _ _ _ _` mp_tac >>
  simp[le_transfer_generates_def, memory_config_def] >> strip_tac
  >- (qpat_x_assum `ctx.lctx_bp = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
      `bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = []` by
        (irule le_analyzed_read_output_untracked >> simp[] >> qexists `gen` >> simp[]) >>
      simp[]) >>
  rpt strip_tac >>
  `v IN pointer_derived_vars fn R` by
    (irule le_ptr_closure >> metis_tac[]) >>
  metis_tac[]
QED

Overload "le_memory_copy_sources" = ``
  \fn bp graph.
    (!v. bp_get_ptrs bp v <> [] ==>
      dfg_get_def graph v = dfg_get_def (dfg_build_function fn) v) /\
    (!v src di.
      (?bb i. def_available_at fn bb (SOME i) v) /\
      FLOOKUP graph.dfg_defs v = SOME di /\ di.inst_opcode = ASSIGN /\
      di.inst_operands = [Var src] /\
      dfg_get_def (dfg_build_function fn) v <> SOME di ==>
      !aid off. ~MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp src))
``

Theorem le_memory_copy_sources_add:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  le_configured_context ctx /\ ctx.lctx_config = memory_config /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  FINITE R /\
  (!inst out rest.
     MEM inst (fn_insts fn) /\
     (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
      inst.inst_opcode = BUMP) /\
     inst.inst_outputs = out::rest ==> out IN R) /\
  (!inst a v.
     MEM inst (fn_insts fn) /\ inst.inst_opcode = MSTORE /\
     inst.inst_operands = [a; Var v] ==>
     v NOTIN pointer_derived_vars fn R) /\
  MEM bb fn.fn_blocks /\ n < LENGTH bb.bb_instructions /\
  i = EL n bb.bb_instructions /\ i.inst_opcode = MLOAD /\ i.inst_outputs = [v] /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) bb.bb_label n)) key =
    SOME [op] /\
  le_memory_copy_sources fn ctx.lctx_bp graph ==>
  le_memory_copy_sources fn ctx.lctx_bp (dfg_add_defs graph [v] (mk_assign_inst i op))
Proof
  strip_tac >>
  `MEM i bb.bb_instructions /\ MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  `bp_get_ptrs ctx.lctx_bp v = []` by
    (simp[] >> irule le_analyzed_read_output_untracked >> simp[] >>
     qexists `i` >> simp[]) >>
  conj_tac
  >- (qx_genl_tac [`u`] >> strip_tac >>
      `u <> v` by metis_tac[] >>
      simp[dfg_get_def_def, dfg_add_defs_def, FLOOKUP_UPDATE] >> metis_tac[dfg_get_def_def]) >>
  qx_genl_tac [`u`, `src`, `di`] >>
  Cases_on `u = v`
  >- (strip_tac >>
      `di = mk_assign_inst i op` by gvs[dfg_add_defs_def, FLOOKUP_UPDATE] >>
      `op = Var src` by fs[mk_assign_inst_def] >>
      `fn_reachable fn bb.bb_label` by
        (match_mp_tac (Q.INST [`bb` |-> `bb'`, `point` |-> `SOME i'`,
           `di` |-> `i`, `u` |-> `v`] le_available_definition_reachable) >>
         gvs[]) >>
      match_mp_tac (Q.INST [`R` |-> `R`, `ctx` |-> `ctx`, `bb` |-> `bb`,
        `n` |-> `n`, `key` |-> `key`] le_memory_singleton_operand_no_allocation) >>
      gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[dfg_add_defs_def, FLOOKUP_UPDATE] >> metis_tac[]
QED

Triviality le_memory_tracked_operand_original:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
  bp = bp_analyze (cfg_analyze fn) fn /\
  le_load_copy_graph ctx fn graph /\ le_memory_copy_sources fn bp graph /\
  le_phi_sink_graph graph live names rename /\
  set (fn_all_vars fn) SUBSET names /\
  (!u. bp_get_ptrs bp u <> [] ==> dfg_get_def live u = dfg_get_def (dfg_build_function fn) u) /\
  i.inst_opcode <> PHI /\ MEM addr i.inst_operands /\
  normalize_operand live [] addr = Var v /\
  MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp v) ==>
  normalize_operand (dfg_build_function fn) [] addr = Var v /\
  ?src. addr = Var src /\ bp_get_ptrs bp src = bp_get_ptrs bp v
Proof
  strip_tac >>
  `!u. addr = Var u ==> u IN names` by
    (rpt strip_tac >>
     `MEM (Var u) i.inst_operands` by metis_tac[] >>
     fs[SUBSET_DEF] >> metis_tac[inst_operand_var_in_fn_all_vars]) >>
  `v IN names` by
    (`bp_get_ptrs bp v <> []` by metis_tac[MEM] >>
     `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
     `MEM v (fn_all_vars fn)` by metis_tac[le_analyzed_tracked_var_source] >>
     fs[SUBSET_DEF]) >>
  `normalize_operand live [] addr = normalize_operand graph [] addr` by
    (match_mp_tac (Q.INST [`names` |-> `names`, `rename` |-> `rename`]
       le_phi_sink_normalize_present) >> simp[] >> metis_tac[]) >>
  `normalize_operand graph [] addr = Var v` by metis_tac[] >>
  `!u. addr = Var u ==> def_available_at fn bb (SOME i) u` by
    (rpt strip_tac >> irule le_reachable_ssa_ordinary_available >> metis_tac[]) >>
  mp_tac (Q.INST [`ctx` |-> `ctx`, `fn` |-> `fn`, `bb` |-> `bb`,
    `i` |-> `i`, `bp` |-> `bp`, `aid` |-> `aid`, `off` |-> `off`]
    le_copy_graph_normalize_allocation) >>
  disch_then (qspecl_then [`graph`, `[]`, `addr`, `v`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  metis_tac[]
QED

Theorem le_memory_allocated_read_key_original:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
  bp = bp_analyze (cfg_analyze fn) fn /\
  le_load_copy_graph ctx fn graph /\ le_memory_copy_sources fn bp graph /\
  le_phi_sink_graph graph live names rename /\
  set (fn_all_vars fn) SUBSET names /\
  (!u. bp_get_ptrs bp u <> [] ==> dfg_get_def live u = dfg_get_def (dfg_build_function fn) u) /\
  i.inst_opcode = MLOAD /\ i.inst_operands = [addr] /\
  load_get_read_key live bp AddrSp_Memory (normalize_operand live []) i = LK_Op (Var v) /\
  MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp v) ==>
  load_get_read_key (dfg_build_function fn) bp AddrSp_Memory
    (normalize_operand (dfg_build_function fn) []) i = LK_Op (Var v) /\
  ?src. addr = Var src /\ bp_get_ptrs bp src = bp_get_ptrs bp v
Proof
  strip_tac >>
  `bp_get_read_location live bp i AddrSp_Memory =
   bp_get_read_location (dfg_build_function fn) bp i AddrSp_Memory` by
    (`MEM (i.inst_opcode,AddrSp_Memory)
        [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
         (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata)]` by simp[] >>
     drule_all le_configured_read_location >>
     disch_then (fn th => PURE_REWRITE_TAC [th]) >>
     irule le_segment_tracked_defs_congruent >> simp[]) >>
  `~ml_is_fixed (bp_get_read_location live bp i AddrSp_Memory) /\
   normalize_operand live [] addr = Var v` by
    (qpat_x_assum `load_get_read_key live _ _ _ _ = _` mp_tac >>
     simp[load_get_read_key_def, use_memloc_for_read_def] >>
     IF_CASES_TAC >> simp[]) >>
  `normalize_operand (dfg_build_function fn) [] addr = Var v /\
    ?src. addr = Var src /\ bp_get_ptrs bp src = bp_get_ptrs bp v` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `bp` |-> `bp`, `bb` |-> `bb`,
        `ctx` |-> `ctx`, `graph` |-> `graph`, `i` |-> `i`, `live` |-> `live`,
        `names` |-> `names`, `rename` |-> `rename`, `aid` |-> `aid`, `off` |-> `off`]
       le_memory_tracked_operand_original) >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
     simp[]) >>
  simp[load_get_read_key_def, use_memloc_for_read_def] >>
  metis_tac[]
QED

Theorem le_memory_allocated_access_key_original:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
  ctx.lctx_dfg = dfg_build_function fn /\ ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  le_configured_context ctx /\ ctx.lctx_addr_space = AddrSp_Memory /\
  le_load_copy_graph ctx fn graph /\ le_memory_copy_sources fn ctx.lctx_bp graph /\
  le_phi_sink_graph graph live names rename /\ set (fn_all_vars fn) SUBSET names /\
  (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==> dfg_get_def live v = dfg_get_def ctx.lctx_dfg v) /\
  (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key).ml_alloca =
    SOME (Allocation aid) /\
  le_transfer_generates (ctx with lctx_dfg := live) i key gen ==>
  le_transfer_generates ctx i key gen
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `le_transfer_generates _ _ _ _` mp_tac >>
  simp[le_transfer_generates_def] >> strip_tac
  >- suspend "read" >>
  suspend "write"
QED

Resume le_memory_allocated_access_key_original[read]:
  `i.inst_opcode = MLOAD` by
    gvs[le_configured_context_def, memory_config_def, storage_config_def,
      transient_config_def, dload_config_def, calldataload_config_def] >>
  `bp_get_read_location live ctx.lctx_bp i AddrSp_Memory =
    bp_get_read_location ctx.lctx_dfg ctx.lctx_bp i AddrSp_Memory` by
    (`MEM (i.inst_opcode,AddrSp_Memory)
        [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
         (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata)]` by simp[] >>
     drule_all le_configured_read_location >>
     disch_then (fn th => PURE_REWRITE_TAC [th]) >>
     irule le_segment_tracked_defs_congruent >> simp[]) >>
  Cases_on `key`
  >- suspend "read_operand" >>
  gvs[load_get_read_key_def, use_memloc_for_read_def, AllCaseEqs()]
QED

Resume le_memory_allocated_access_key_original[read_operand]:
  rename1 `LK_Op operand = load_get_read_key _ _ _ _ _` >>
  `?v off. operand = Var v /\ MEM (Ptr (Allocation aid) off) (bp_get_ptrs ctx.lctx_bp v)` by
    suspend "read_tracked" >>
  `load_get_read_key ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory
    (normalize_operand ctx.lctx_dfg []) i = LK_Op operand` by
    suspend "read_key" >>
  metis_tac[]
QED

Resume le_memory_allocated_access_key_original[write]:
  `i.inst_opcode = MSTORE` by
    gvs[le_configured_context_def, memory_config_def, storage_config_def,
      transient_config_def, dload_config_def, calldataload_config_def] >>
  `bp_get_write_location live ctx.lctx_bp i AddrSp_Memory =
    bp_get_write_location ctx.lctx_dfg ctx.lctx_bp i AddrSp_Memory` by
    (`MEM (i.inst_opcode,AddrSp_Memory)
        [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)]` by simp[] >>
     drule_all le_configured_write_location >>
     disch_then (fn th => PURE_REWRITE_TAC [th]) >>
     irule le_segment_tracked_defs_congruent >> simp[]) >>
  Cases_on `key`
  >- suspend "write_operand" >>
  gvs[load_get_write_key_def, use_memloc_for_write_def, AllCaseEqs()]
QED

Resume le_memory_allocated_access_key_original[write_operand]:
  rename1 `LK_Op operand = load_get_write_key _ _ _ _ _` >>
  `(operand_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory operand).ml_alloca =
    SOME (Allocation aid)` by fs[load_key_to_memloc_def] >>
  drule le_operand_memloc_allocation >> strip_tac >>
  `MEM (Ptr (Allocation aid) off) (bp_get_ptrs ctx.lctx_bp v)` by
    fs[bp_ptr_from_op_def, AllCaseEqs()] >>
  `~ml_is_fixed (bp_get_write_location live ctx.lctx_bp i AddrSp_Memory) /\
    normalize_operand live [] addr = Var v` by
    (qpat_x_assum `LK_Op operand = _` mp_tac >>
     simp[load_get_write_key_def, use_memloc_for_write_def] >>
     IF_CASES_TAC >> simp[] >> metis_tac[]) >>
  `normalize_operand ctx.lctx_dfg [] addr = Var v` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `bp` |-> `ctx.lctx_bp`, `bb` |-> `bb`,
        `graph` |-> `graph`, `i` |-> `i`, `live` |-> `live`,
        `names` |-> `names`, `rename` |-> `rename`, `off` |-> `off`,
        `ctx` |-> `ctx`, `addr` |-> `addr`, `aid` |-> `aid`, `v` |-> `v`]
       le_memory_tracked_operand_original) >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
     simp[]) >>
  simp[load_get_write_key_def, use_memloc_for_write_def] >> metis_tac[]
QED

Resume le_memory_allocated_access_key_original[read_tracked]:
  fs[load_key_to_memloc_def] >> drule le_operand_memloc_allocation >>
  strip_tac >> fs[bp_ptr_from_op_def, AllCaseEqs()] >>
  qexists_tac `off` >> gvs[]
QED

Resume le_memory_allocated_access_key_original[read_key]:
  mp_tac (Q.INST [`fn` |-> `fn`, `bp` |-> `ctx.lctx_bp`, `bb` |-> `bb`,
    `ctx` |-> `ctx`, `graph` |-> `graph`, `i` |-> `i`, `live` |-> `live`,
    `names` |-> `names`, `rename` |-> `rename`, `aid` |-> `aid`, `off` |-> `off`,
    `addr` |-> `addr`, `v` |-> `v`] le_memory_allocated_read_key_original) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  metis_tac[]
QED

Finalise le_memory_allocated_access_key_original

Triviality le_occ_unallocated_key_demand:
  wf_function fn /\ fn_entry_state fn s0 /\
  le_occ_prefix C fn s0 es i s /\ EVERY (le_occ_nonexempt fn) es /\
  (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca = NONE ==>
  ?fuel vs. vs = frame_visits [] (trace_function fuel C fn s0) /\
    LENGTH (le_occ_visits es) < LENGTH vs /\
    le_key_demanded ctx vs (LENGTH (le_occ_visits es)) key /\
    (!j. j < LENGTH (le_occ_visits es) ==> ~visit_exempt (EL j vs))
Proof
  strip_tac >> drule_all o2HistoryTraceBridgeTheory.le_occ_prefix_trace_visits >>
  disch_then (qx_choosel_then [`fuel`, `visits`, `rest`] (map_every assume_tac o CONJUNCTS)) >>
  drule LIST_REL_LENGTH >> strip_tac >>
  qexistsl [`fuel`, `frame_visits [] (trace_function fuel C fn s0)`] >>
  rpt conj_tac
  >- REFL_TAC
  >- (fs[] >> decide_tac)
  >- simp[le_key_demanded_def]
  >- (qpat_assum `frame_visits [] (trace_function _ _ _ _) = _`
        (fn eq => PURE_REWRITE_TAC [eq]) >>
      match_mp_tac (Q.INST [`pre` |-> `visits`, `rest` |-> `rest`,
        `later` |-> `[(i,s)]`, `fn` |-> `fn`] le_occ_trace_nonexempt) >> simp[])
QED

Theorem le_frozen_visit_key_demand:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\
  le_occ_prefix C original s0 es i s /\ EVERY (le_occ_nonexempt original) es /\
  ~mem_check_exempt original i s /\
  le_transfer_generates (ctx with lctx_dfg := live) i key gen /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    s.vs_current_bb s.vs_inst_idx)) key = SOME operands /\ operands <> [] /\
  eval_operand (HD i.inst_operands) s = SOME w /\
  (ctx.lctx_config.lc_store = SOME i.inst_opcode ==> ?v. eval_operand gen s = SOME v) /\
  (ctx.lctx_addr_space = AddrSp_Memory ==>
    ?graph names rename.
      le_load_copy_graph ctx original graph /\ le_memory_copy_sources original ctx.lctx_bp graph /\
      le_phi_sink_graph graph live names rename /\ set (fn_all_vars original) SUBSET names /\
      (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==> dfg_get_def live v = dfg_get_def ctx.lctx_dfg v)) ==>
  (?fuel vs. vs = frame_visits [] (trace_function fuel C original s0) /\
    LENGTH (le_occ_visits es) < LENGTH vs /\
    le_key_demanded ctx vs (LENGTH (le_occ_visits es)) key /\
    (!j. j < LENGTH (le_occ_visits es) ==> ~visit_exempt (EL j vs))) /\
  (!ml. key = LK_Loc ml ==> le_location_range (le_occ_site ctx.lctx_dfg original es s)
    ml (w2n w) (addr_space_word_scale ctx.lctx_addr_space))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `le_configured_context (ctx with lctx_dfg := live)` by fs[le_configured_context_def] >>
  `fn_entry_label original = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  Cases_on `(load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca`
  >- suspend "unallocated" >>
  rename1 `_ = SOME alloc` >> Cases_on `alloc` >>
  rename1 `_ = SOME (Allocation aid)` >>
  `ctx.lctx_addr_space = AddrSp_Memory` by
    (Cases_on `ctx.lctx_addr_space = AddrSp_Memory` >> simp[] >>
     drule_all (Q.INST [`R` |-> `R`] le_occ_nonmemory_key_untracked) >> simp[]) >>
  `le_transfer_generates ctx i key gen` by suspend "generator" >>
  Q.SUBGOAL_THEN `?aops. aops.iao_ofst = HD i.inst_operands /\
    (mem_read_ops i = SOME aops /\ MEM (w2n w,32) (source_memory_read_ranges i s) \/
     mem_write_ops i = SOME aops /\ MEM (w2n w,32) (source_memory_write_ranges i s))`
    (qx_choose_then `aops` (map_every assume_tac o CONJUNCTS))
  >- suspend "access" >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `original`, `s0` |-> `s0`, `es` |-> `es`,
    `inst` |-> `i`, `gen` |-> `gen`, `ops` |-> `aops`, `R` |-> `R`]
    le_occ_memory_key_demand) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >> gvs[load_key_to_memloc_def, venomEffectsTheory.addr_space_word_scale_def]
QED

Resume le_frozen_visit_key_demand[unallocated]:
  conj_tac >- metis_tac[le_occ_unallocated_key_demand] >>
  gen_tac >> disch_tac >>
  `ml = operand_to_memloc live ctx.lctx_bp ctx.lctx_addr_space (HD i.inst_operands)` by
    (mp_tac (Q.INST [`ctx` |-> `ctx with lctx_dfg := live`, `op` |-> `gen`, `inst` |-> `i`]
       le_configured_generation_location) >> simp[] >> metis_tac[]) >>
  `ml.ml_alloca = NONE` by gvs[load_key_to_memloc_def] >>
  qpat_assum `ml = operand_to_memloc _ _ _ _`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  irule le_operand_location_range >> reverse conj_tac >- metis_tac[] >> rpt strip_tac >>
  gvs[operand_to_memloc_def, bp_segment_from_ops_def]
QED

Resume le_frozen_visit_key_demand[generator]:
  qpat_x_assum `ctx.lctx_addr_space = AddrSp_Memory ==> _` mp_tac >>
  simp[] >> strip_tac >>
  drule le_occ_prefix_active >> strip_tac >>
  drule_all le_active_inst_lookup >> strip_tac >>
  `MEM bb original.fn_blocks /\ MEM i bb.bb_instructions /\ fn_reachable original bb.bb_label` by
    metis_tac[lookup_block_MEM, EL_MEM, le_occ_prefix_reachable, lookup_block_label] >>
  mp_tac (Q.INST [`fn` |-> `original`, `bb` |-> `bb`, `ctx` |-> `ctx`, `live` |-> `live`,
    `names` |-> `names`, `rename` |-> `rename`, `graph` |-> `graph`, `aid` |-> `aid`]
    le_memory_allocated_access_key_original) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  simp[]
QED

Resume le_frozen_visit_key_demand[access]:
  qpat_x_assum `le_transfer_generates ctx _ _ _` mp_tac >>
  simp[le_transfer_generates_def] >> strip_tac
  >- (drule_all le_configured_load_opcode >> strip_tac >>
      gvs[mem_read_ops_def, source_memory_read_ranges_def] >>
      qexists_tac `<|iao_ofst := addr; iao_size := SOME (Lit 32w);
        iao_max_size := SOME (Lit 32w)|>` >> simp[]) >>
  drule_all le_configured_store_opcode >> strip_tac >>
  gvs[mem_write_ops_def, codegenRelTheory.source_memory_write_ranges_def,
    codegenRelTheory.fixed_source_write_range_def] >>
  qexists_tac `<|iao_ofst := addr; iao_size := SOME (Lit 32w);
    iao_max_size := SOME (Lit 32w)|>` >> simp[]
QED

Finalise le_frozen_visit_key_demand

Overload "le_trace_key_demand" = ``
  \C original s0 ctx k key.
    ?fuel vs. vs = frame_visits [] (trace_function fuel C original s0) /\
      k < LENGTH vs /\ le_key_demanded ctx vs k key /\
      (!j. j < k ==> ~visit_exempt (EL j vs))``

Theorem le_occ_join_key_demand:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  le_occ_prefix C original s0 h i s /\ EVERY (le_occ_nonexempt original) h /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    s.vs_current_bb s.vs_inst_idx)) key = SOME ops /\ 1 < LENGTH ops /\
  le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h)) key /\
  h = pre ++ PhiOcc join u p :: suffix /\
  join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
  (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) ==>
  le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits pre)) key
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH (le_occ_visits pre) <= LENGTH (le_occ_visits h)` by
    (qpat_assum `h = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[o2HistoryTraceBridgeTheory.le_occ_visits_append, o2HistoryTraceBridgeTheory.le_occ_visits_def]) >>
  qpat_x_assum `?fuel vs. vs = frame_visits [] (trace_function fuel C original s0) /\ _`
    (qx_choosel_then [`fuel`, `vs`] (map_every assume_tac o CONJUNCTS)) >>
  Cases_on `ctx.lctx_addr_space = AddrSp_Memory`
  >- suspend "memory" >>
  `fn_entry_label original = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `ops <> []` by (Cases_on `ops` >> gvs[]) >>
  drule_all (Q.INST [`R` |-> `R`, `fn` |-> `original`] le_occ_nonmemory_key_untracked) >>
  strip_tac >> qexistsl [`fuel`, `vs`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[le_key_demanded_def] >> rpt strip_tac >> metis_tac[LESS_EQ_LESS_TRANS, LESS_LESS_EQ_TRANS]
QED

Resume le_occ_join_key_demand[memory]:
  drule_all le_occ_prefix_demand_trace >>
  disch_then (qx_choosel_then [`m`, `ws`, `visits`, `trace_rest`] (map_every assume_tac o CONJUNCTS)) >>
  `le_dyn_rooted original ws` by
    (`!inst out rest. MEM inst (fn_insts original) /\
        (inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
        inst.inst_outputs = out::rest ==> out IN R` by metis_tac[] >>
     mp_tac (Q.INST [`fn` |-> `original`, `s` |-> `s0`] le_dyn_rooted_trace) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`m`, `C`] mp_tac) >>
     metis_tac[loadElimDynArithTheory.le_dyn_arith_ok_from_affine]) >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `original`, `ctx` |-> `ctx`, `s0` |-> `s0`,
    `h` |-> `h`, `i` |-> `i`, `s` |-> `s`, `vs` |-> `ws`, `fuel` |-> `m`,
    `ops` |-> `ops`, `key` |-> `key`, `join` |-> `join`, `u` |-> `u`, `p` |-> `p`,
    `pre` |-> `pre`, `suffix` |-> `suffix`] le_memory_join_witness) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (strip_assume_tac o CONJUNCT1) >>
  `LENGTH (le_occ_visits h) < LENGTH ws` by
    (qpat_assum `LIST_REL _ _ visits` (assume_tac o MATCH_MP LIST_REL_LENGTH) >>
     qpat_assum `ws = visits ++ trace_rest` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [LENGTH_APPEND, LENGTH]) >>
     REWRITE_TAC [LENGTH_APPEND] >> decide_tac) >>
  qexistsl [`m`, `ws`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- decide_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> disch_tac >>
  qpat_assum `!j. j < LENGTH (le_occ_visits h) ==> ~visit_exempt (EL j ws)` match_mp_tac >>
  decide_tac
QED

Finalise le_occ_join_key_demand

Theorem le_frozen_visit_key_address_option:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ le_configured_context ctx /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. key = LK_Op (Var v) ==> v IN names) /\
  ((i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
    key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand live []) i) \/
   (ctx.lctx_config.lc_store = SOME i.inst_opcode /\ i.inst_operands = [addr;value] /\
    key = load_get_write_key live ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand live []) i)) ==>
  le_key_address ctx.lctx_addr_space key s = OPTION_MAP w2n (eval_operand addr s)
Proof
  strip_tac >>
  `i.inst_opcode <> PHI /\ MEM addr i.inst_operands` by
    gvs[le_configured_context_def, memory_config_def, storage_config_def,
        transient_config_def, dload_config_def, calldataload_config_def] >>
  `eval_operand (normalize_operand graph [] addr) s = eval_operand addr s` by
    metis_tac[le_occ_operand_copy_normalize] >>
  qpat_x_assum `key = _` SUBST_ALL_TAC
  >- suspend "load" >>
  suspend "store"
QED

Resume le_frozen_visit_key_address_option[load]:
  drule_all le_configured_load_opcode >> strip_tac >>
  `load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space (normalize_operand live []) i =
   load_get_read_key graph ctx.lctx_bp ctx.lctx_addr_space (normalize_operand graph []) i` by
    (irule le_empty_read_key_phi_sinks >> metis_tac[]) >>
  asm_rewrite_tac[] >> Cases_on `i.inst_opcode = DLOAD`
  >- (gvs[load_get_read_key_def, use_memloc_for_read_def]) >>
  irule le_empty_read_key_address_option >> gvs[] >> metis_tac[]
QED

Resume le_frozen_visit_key_address_option[store]:
  drule_all le_configured_store_opcode >> strip_tac >>
  `load_get_write_key live ctx.lctx_bp ctx.lctx_addr_space (normalize_operand live []) i =
   load_get_write_key graph ctx.lctx_bp ctx.lctx_addr_space (normalize_operand graph []) i` by
    (irule le_empty_write_key_phi_sinks >> metis_tac[]) >>
  asm_rewrite_tac[] >> irule le_empty_write_key_address_option >> metis_tac[]
QED
Finalise le_frozen_visit_key_address_option

Theorem le_frozen_visit_key_address:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ le_configured_context ctx /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. key = LK_Op (Var v) ==> v IN names) /\
  eval_operand addr s = SOME a /\
  ((i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
    key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand live []) i) \/
   (ctx.lctx_config.lc_store = SOME i.inst_opcode /\ i.inst_operands = [addr;value] /\
    key = load_get_write_key live ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand live []) i)) ==>
  le_key_address ctx.lctx_addr_space key s = SOME (w2n a)
Proof
  metis_tac[le_frozen_visit_key_address_option, optionTheory.OPTION_MAP_DEF]
QED

Theorem le_frozen_visit_key_address_at:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ le_configured_context ctx /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names /\
    (bp_get_ptrs ctx.lctx_bp v = [] \/
     !u. bp_get_ptrs ctx.lctx_bp u <> [] ==> dfg_get_def live u = dfg_get_def graph u)) /\
  (!v. key = LK_Op (Var v) ==> v IN names) /\
  eval_operand addr s = SOME w /\
  ((i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
    key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand live []) i /\
    (ml_is_fixed (bp_get_read_location graph ctx.lctx_bp i ctx.lctx_addr_space) ==>
     le_location_range sites (bp_get_read_location graph ctx.lctx_bp i ctx.lctx_addr_space)
       (w2n w) (addr_space_word_scale ctx.lctx_addr_space))) \/
   (ctx.lctx_config.lc_store = SOME i.inst_opcode /\ i.inst_operands = [addr;value] /\
    key = load_get_write_key live ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand live []) i /\
    (ml_is_fixed (bp_get_write_location graph ctx.lctx_bp i ctx.lctx_addr_space) ==>
     le_location_range sites (bp_get_write_location graph ctx.lctx_bp i ctx.lctx_addr_space)
       (w2n w) (addr_space_word_scale ctx.lctx_addr_space)))) ==>
  le_key_address_at sites ctx.lctx_addr_space key s = SOME (w2n w)
Proof
  strip_tac >>
  (`i.inst_opcode <> PHI /\ MEM addr i.inst_operands` by
     gvs[le_configured_context_def, memory_config_def, storage_config_def,
         transient_config_def, dload_config_def, calldataload_config_def] >>
   `eval_operand (normalize_operand graph [] addr) s = SOME w` by
     metis_tac[le_occ_operand_copy_normalize])
  >- suspend "read" >> suspend "write"
QED

Resume le_frozen_visit_key_address_at[read]:
  drule_all le_configured_load_opcode >> strip_tac >>
  `key = load_get_read_key graph ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand graph []) i` by
    (qpat_assum `key = _` SUBST1_TAC >> irule le_read_key_phi_sinks >> metis_tac[]) >>
  Cases_on `i.inst_opcode = DLOAD`
  >- gvs[load_get_read_key_def, use_memloc_for_read_def, le_key_address_at_def] >>
  qpat_x_assum `key = load_get_read_key graph _ _ _ _` SUBST_ALL_TAC >>
  irule le_configured_read_key_address_at >> rpt conj_tac
  >- (qexists `addr` >> simp[])
  >- metis_tac[] >> gvs[]
QED

Resume le_frozen_visit_key_address_at[write]:
  drule_all le_configured_store_opcode >> strip_tac >>
  `key = load_get_write_key graph ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand graph []) i` by
    (qpat_assum `key = _` SUBST1_TAC >> irule le_write_key_phi_sinks >> metis_tac[]) >>
  qpat_x_assum `key = load_get_write_key graph _ _ _ _` SUBST_ALL_TAC >>
  irule le_configured_write_key_address_at >> metis_tac[]
QED
Finalise le_frozen_visit_key_address_at

Theorem le_frozen_visit_load_value:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ le_configured_context ctx /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. key = LK_Op (Var v) ==> v IN names) /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
  i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i /\
  step_inst fuel C i s = OK t ==>
  ?w. le_key_read ctx.lctx_addr_space key s = SOME w /\ t = update_var out w s
Proof
  strip_tac >> drule_all le_configured_load_opcode >> strip_tac >>
  `?a. eval_operand addr s = SOME a` by metis_tac[le_generating_load_address_exists] >>
  pop_assum strip_assume_tac >>
  `le_key_address ctx.lctx_addr_space key s = SOME (w2n a)` by
    (irule le_frozen_visit_key_address >> metis_tac[]) >>
  drule_all le_generating_load_state >> strip_tac >>
  qexists_tac `v` >> simp[le_key_read_def]
QED

Theorem le_frozen_visit_load_value_at:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\ le_occ_prefix C fn s0 es i s /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  le_copy_graph_sound graph es /\ le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. key = LK_Op (Var v) ==> v IN names) /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
  i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space (normalize_operand live []) i /\
  (!ml w. key = LK_Loc ml /\ eval_operand addr s = SOME w ==>
    le_location_range site ml (w2n w) (addr_space_word_scale ctx.lctx_addr_space)) /\
  step_inst fuel C i s = OK t ==>
  ?w. le_key_read_at site ctx.lctx_addr_space key s = SOME w /\ t = update_var out w s
Proof
  strip_tac >> drule_all le_configured_load_opcode >> strip_tac >>
  drule_all le_generating_load_address_exists >> strip_tac >>
  `le_key_address_at site ctx.lctx_addr_space key s = SOME (w2n w)` by suspend "address" >>
  drule_all le_generating_load_state >> strip_tac >>
  qexists `v` >> simp[le_key_read_at_def]
QED

Resume le_frozen_visit_load_value_at[address]:
  Cases_on `key`
  >- (rename1 `LK_Op operand = load_get_read_key _ _ _ _ _` >>
      `operand = normalize_operand live [] addr` by
        gvs[load_get_read_key_def, AllCaseEqs()] >>
      `normalize_operand live [] addr = normalize_operand graph [] addr` by
        (irule le_phi_sink_normalize_present >> metis_tac[]) >>
      `i.inst_opcode <> PHI /\ MEM addr i.inst_operands` by gvs[] >>
      `eval_operand (normalize_operand graph [] addr) s = eval_operand addr s` by
        metis_tac[le_occ_operand_copy_normalize] >>
      simp[le_key_address_at_def]) >>
  rename1 `LK_Loc ml = load_get_read_key _ _ _ _ _` >>
  `ml_is_fixed ml` by gvs[load_get_read_key_def, AllCaseEqs()] >>
  irule le_fixed_range_key_address >> metis_tac[]
QED
Finalise le_frozen_visit_load_value_at

Theorem le_frozen_visit_source_load:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ le_configured_context ctx /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. key = LK_Op (Var v) ==> v IN names) /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
  i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i /\
  le_key_read ctx.lctx_addr_space key s = SOME w ==>
  step_inst fuel C i s = OK (update_var out w s)
Proof
  strip_tac >>
  `le_key_address ctx.lctx_addr_space key s = OPTION_MAP w2n (eval_operand addr s)` by
    (irule le_frozen_visit_key_address_option >> metis_tac[]) >>
  drule_all le_configured_load_opcode >> strip_tac >>
  Cases_on `eval_operand addr s` >> gvs[le_key_read_def] >>
  simp[Once step_inst_def] >>
  gvs[step_inst_base_opcode_eqs, exec_read1_def]
QED

Theorem le_frozen_visit_source_load_at:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_state fn s0 /\
  le_occ_prefix C fn s0 es i s /\ le_configured_context ctx /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. key = LK_Op (Var v) ==> v IN names) /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
  i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space (normalize_operand live []) i /\
  (!ml a. key = LK_Loc ml /\ eval_operand addr s = SOME a ==>
    le_location_range site ml (w2n a) (addr_space_word_scale ctx.lctx_addr_space)) /\
  le_key_read_at site ctx.lctx_addr_space key s = SOME w ==>
  step_inst fuel C i s = OK (update_var out w s)
Proof
  strip_tac >>
  drule_all le_configured_load_opcode >> strip_tac >>
  `i.inst_opcode <> PHI /\ MEM addr i.inst_operands` by gvs[] >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `le_key_address_at site ctx.lctx_addr_space key s = OPTION_MAP w2n (eval_operand addr s)` by
    suspend "address" >>
  Cases_on `eval_operand addr s` >> gvs[le_key_read_at_def] >>
  simp[Once step_inst_def] >>
  gvs[step_inst_base_opcode_eqs, exec_read1_def]
QED

Resume le_frozen_visit_source_load_at[address]:
  Cases_on `key`
  >- (rename1 `LK_Op operand = load_get_read_key _ _ _ _ _` >>
      `operand = normalize_operand live [] addr` by gvs[load_get_read_key_def, AllCaseEqs()] >>
      `normalize_operand live [] addr = normalize_operand graph [] addr` by
        (irule le_phi_sink_normalize_present >> metis_tac[]) >>
      `eval_operand (normalize_operand graph [] addr) s = eval_operand addr s` by
        metis_tac[le_occ_operand_copy_normalize] >>
      simp[le_key_address_at_def]) >>
  rename1 `LK_Loc ml = load_get_read_key _ _ _ _ _` >>
  `ml_is_fixed ml` by gvs[load_get_read_key_def, AllCaseEqs()] >>
  `?a. eval_operand addr s = SOME a` by suspend "available" >>
  pop_assum strip_assume_tac >>
  qpat_assum `eval_operand addr s = SOME a` (fn th => PURE_REWRITE_TAC [th, optionTheory.OPTION_MAP_DEF]) >>
  irule le_fixed_range_key_address >> metis_tac[]
QED

Resume le_frozen_visit_source_load_at[available]:
  namedCases_on `addr` ["literal", "v", "lbl"] >> simp[eval_operand_def]
  >- (drule le_occ_prefix_active >> strip_tac >>
      drule_all le_active_inst_lookup >> strip_tac >>
      `fn_reachable fn bb.bb_label /\ MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
        metis_tac[le_occ_prefix_reachable, lookup_block_MEM, EL_MEM] >>
      `def_available_at fn bb (SOME i) v` by
        (irule le_reachable_ssa_ordinary_available >> gvs[]) >>
      drule_all le_occ_available_value >> simp[]) >>
  `i.inst_opcode <> DLOAD` by gvs[load_get_read_key_def, use_memloc_for_read_def] >>
  `MEM (i.inst_opcode,ctx.lctx_addr_space)
    [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage); (TLOAD,AddrSp_Transient);
     (CALLDATALOAD,AddrSp_Calldata)]` by fs[] >>
  drule_all le_configured_read_location >> disch_then (qspecl_then [`ctx.lctx_bp`, `live`] assume_tac) >>
  gvs[load_get_read_key_def, bp_segment_from_ops_def, ml_is_fixed_def, ml_undefined_def,
    AllCaseEqs()]
QED
Finalise le_frozen_visit_source_load_at

Theorem le_frozen_lattice_sound_from_witness:
  le_configured_context ctx /\
  (!h i s key op.
     le_occ_prefix C original s0 h i s /\
     FLOOKUP (unwrap_load_lattice
       (df_at NONE (load_analyze ctx original) s.vs_current_bb s.vs_inst_idx)) key =
       SOME [op] /\
     demanded h s key ==>
     ?a g mid. le_lattice_witness ctx sites dfg_empty key op op a h s g mid) /\
  (!h i s key vs pre join u p suffix.
     le_occ_prefix C original s0 h i s /\
     FLOOKUP (unwrap_load_lattice
       (df_at NONE (load_analyze ctx original) s.vs_current_bb s.vs_inst_idx)) key =
       SOME vs /\ 1 < LENGTH vs /\
     h = pre ++ PhiOcc join u p :: suffix /\
     join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
     (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) /\
     demanded h s key ==>
     ?a. le_key_address_at (sites h s) ctx.lctx_addr_space key s = SOME a /\
         le_key_address_at (sites pre u) ctx.lctx_addr_space key u = SOME a /\
         a < dimword (:256) /\
         EVERY (le_occ_keeps ctx.lctx_addr_space a) (PhiOcc join u p :: suffix)) /\
  (!h i s pre bb u p suffix pred key op.
     le_occ_prefix C original s0 h i s /\
     h = pre ++ PhiOcc bb u p :: suffix /\ pre <> [] /\
     u.vs_prev_bb = SOME pred /\
     FLOOKUP (unwrap_load_lattice
       (df_boundary NONE (load_analyze ctx original) pred)) key = SOME [op] /\
     demanded pre u key ==>
     ?a g mid. le_lattice_witness ctx sites dfg_empty key op op a pre u g mid) ==>
  le_frozen_lattice_sound C original original sites demanded
    ctx.lctx_addr_space (load_analyze ctx original) s0
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[le_frozen_lattice_sound_def, SF ETA_ss] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> gvs[]
  >- metis_tac[le_lattice_witness_value]
  >- (qpat_x_assum `!i s key vs pre join u p suffix. _ ==> ?a. _`
        (qspecl_then [`i`, `s`, `key`, `vs`, `pre`, `join`, `u`, `p`, `suffix`] mp_tac) >>
      impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> strip_tac >>
      match_mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `original`, `i` |-> `i`,
        `s0` |-> `s0`, `a` |-> `a`]
        le_lattice_join_witness_value) >> simp[]) >>
  metis_tac[le_lattice_predecessor_witness_value]
QED

Theorem le_nonmemory_lattice_sound_initial:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ FINITE R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  (!inst v rest.
    MEM inst (fn_insts fn) /\ MEM inst.inst_opcode le_nonmemory_opcodes /\
    inst.inst_operands = Var v :: rest ==> v NOTIN pointer_derived_vars fn R) /\
  le_configured_context ctx /\ ctx.lctx_addr_space <> AddrSp_Memory /\
  ctx.lctx_dfg = dfg_build_function fn /\ ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  wf_alias_sets ctx.lctx_aliases /\ fn_entry_label fn = SOME s0.vs_current_bb ==>
  le_frozen_lattice_sound C fn fn (le_occ_site dfg fn) demanded
    ctx.lctx_addr_space (load_analyze ctx fn) s0
Proof
  strip_tac >>
  `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  match_mp_tac le_frozen_lattice_sound_from_witness >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> gvs[]
  >- (drule_all le_nonmemory_singleton_witness >>
      disch_then (qspec_then `le_occ_site dfg fn` ACCEPT_TAC))
  >- (mp_tac (Q.INST [`C` |-> `C`, `R` |-> `R`, `ctx` |-> `ctx`, `fn` |-> `fn`,
        `h` |-> `pre ++ PhiOcc join u p :: suffix`, `i` |-> `i`, `s0` |-> `s0`,
        `ops` |-> `vs`, `sites` |-> `le_occ_site dfg fn`] le_nonmemory_join_witness) >>
      simp[] >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  mp_tac (Q.INST [`C` |-> `C`, `ctx` |-> `ctx`, `fn` |-> `fn`, `i` |-> `i`,
    `s0` |-> `s0`, `dfg` |-> `dfg`] le_occ_predecessor_singleton_witness) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> drule_all le_nonmemory_singleton_witness >> metis_tac[]) >>
  metis_tac[]
QED

Theorem le_frozen_lattice_witness:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  sites = le_occ_site ctx.lctx_dfg original /\
  demanded = (\h _. demand_at (LENGTH (le_occ_visits h))) /\
  (!k key. demand_at k key ==> ?fuel vs.
    vs = frame_visits [] (trace_function fuel C original s0) /\ k < LENGTH vs /\
    le_key_demanded ctx vs k key /\ (!j. j < k ==> ~visit_exempt (EL j vs))) ==>
  (!h i s key op.
     le_occ_prefix C original s0 h i s /\
     FLOOKUP (unwrap_load_lattice
       (df_at NONE (load_analyze ctx original) s.vs_current_bb s.vs_inst_idx)) key =
       SOME [op] /\
     demanded h s key ==>
     ?a g mid. le_lattice_witness ctx sites dfg_empty key op op a h s g mid) /\
  (!h i s key vs pre join u p suffix.
     le_occ_prefix C original s0 h i s /\
     FLOOKUP (unwrap_load_lattice
       (df_at NONE (load_analyze ctx original) s.vs_current_bb s.vs_inst_idx)) key =
       SOME vs /\ 1 < LENGTH vs /\
     h = pre ++ PhiOcc join u p :: suffix /\
     join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
     (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) /\
     demanded h s key ==>
     ?a. le_key_address_at (sites h s) ctx.lctx_addr_space key s = SOME a /\
         le_key_address_at (sites pre u) ctx.lctx_addr_space key u = SOME a /\
         a < dimword (:256) /\
         EVERY (le_occ_keeps ctx.lctx_addr_space a) (PhiOcc join u p :: suffix)) /\
  (!h i s pre bb u p suffix pred key op.
     le_occ_prefix C original s0 h i s /\
     h = pre ++ PhiOcc bb u p :: suffix /\ pre <> [] /\
     u.vs_prev_bb = SOME pred /\
     FLOOKUP (unwrap_load_lattice
       (df_boundary NONE (load_analyze ctx original) pred)) key = SOME [op] /\
     demanded pre u key ==>
     ?a g mid. le_lattice_witness ctx sites dfg_empty key op op a pre u g mid)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ssa_form original` by metis_tac[le_reachable_ssa_unique] >>
  `fn_entry_label original = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `!inst v rest.
    MEM inst (fn_insts original) /\ MEM inst.inst_opcode le_nonmemory_opcodes /\
    inst.inst_operands = Var v :: rest ==> v NOTIN pointer_derived_vars original R` by
    fs[non_mem_addr_ok_def] >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label original))
    (cfg_analyze original) original.fn_blocks) (cfg_analyze original).cfg_dfs_pre
    (load_analyze ctx original)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  `!h i s k key. le_occ_prefix C original s0 h i s /\ demand_at k key ==>
    ?fuel vs visits trace_rest.
      vs = frame_visits [] (trace_function fuel C original s0) /\ vs = visits ++ trace_rest /\
      LIST_REL (\(j,x) (e,f,l,y). f = original /\ j = l /\ x = y)
        (le_occ_visits h ++ [(i,s)]) visits /\
      le_key_demanded ctx vs k key /\ (!j. j < k ==> ~visit_exempt (EL j vs)) /\
      le_dyn_rooted original vs` by suspend "cover" >>
  qpat_x_assum `sites = _` SUBST_ALL_TAC >>
  qpat_x_assum `demanded = _` SUBST_ALL_TAC >>
  BETA_TAC >>
  Cases_on `ctx.lctx_addr_space = AddrSp_Memory`
  >- suspend "memory" >>
  suspend "nonmemory"
QED

Resume le_frozen_lattice_witness[cover]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!k key. demand_at _ _ ==> _` drule >>
  disch_then (qx_choosel_then [`fuel`, `vs`] (map_every assume_tac o CONJUNCTS)) >>
  drule_all le_occ_prefix_demand_trace >>
  disch_then (qx_choosel_then [`m`, `ws`, `pre`, `rest`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`m`, `ws`, `pre`, `rest`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  `!inst out rest. MEM inst (fn_insts original) /\
    (inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R` by metis_tac[] >>
  mp_tac (Q.INST [`fn` |-> `original`, `s` |-> `s0`] le_dyn_rooted_trace) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`m`, `C`] mp_tac) >>
  impl_tac >- metis_tac[loadElimDynArithTheory.le_dyn_arith_ok_from_affine] >>
  metis_tac[]
QED

Resume le_frozen_lattice_witness[nonmemory]:
  rpt conj_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS)
  >- (drule_all (Q.INST [`fn` |-> `original`] le_nonmemory_singleton_witness) >>
      disch_then (qspec_then `le_occ_site ctx.lctx_dfg original` ACCEPT_TAC))
  >- (mp_tac (Q.INST [`C` |-> `C`, `R` |-> `R`, `ctx` |-> `ctx`, `fn` |-> `original`,
        `h` |-> `h`, `i` |-> `i`, `s0` |-> `s0`,
        `ops` |-> `vs`, `sites` |-> `le_occ_site ctx.lctx_dfg original`] le_nonmemory_join_witness) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  mp_tac (Q.INST [`C` |-> `C`, `ctx` |-> `ctx`, `fn` |-> `original`, `i` |-> `i`,
    `s0` |-> `s0`, `dfg` |-> `ctx.lctx_dfg`] le_occ_predecessor_singleton_witness) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- metis_tac[] >>
      rpt strip_tac >> drule_all le_nonmemory_singleton_witness >> metis_tac[]) >>
  simp[]
QED

Resume le_frozen_lattice_witness[memory]:
  rpt conj_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS)
  >- suspend "singleton"
  >- suspend "join" >>
  suspend "predecessor"
QED

Resume le_frozen_lattice_witness[singleton]:
  qpat_assum `!h i s k key. _ ==> _`
    (qspecl_then [`h`, `i`, `s`, `LENGTH (le_occ_visits h)`, `key`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `EVERY (le_occ_nonexempt original) h` by
    metis_tac[le_occ_nonexempt_from_trace, LESS_EQ_REFL] >>
  drule_all le_memory_singleton_witness >> simp[]
QED

Resume le_frozen_lattice_witness[join]:
  qpat_assum `!h i s k key. _ ==> _`
    (qspecl_then [`h`, `i`, `s`, `LENGTH (le_occ_visits h)`, `key`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `EVERY (le_occ_nonexempt original) h` by
    metis_tac[le_occ_nonexempt_from_trace, LESS_EQ_REFL] >>
  drule_all le_memory_join_witness >> simp[]
QED

Resume le_frozen_lattice_witness[predecessor]:
  rename1 `h = hist_pre ++ PhiOcc bb u p :: suffix` >>
  qpat_assum `!h i s k key. _ ==> _`
    (qspecl_then [`h`, `i`, `s`, `LENGTH (le_occ_visits hist_pre)`, `key`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `LIST_REL (\(j,x) (e,f,l,y). f = original /\ j = l /\ x = y)
    (le_occ_visits hist_pre ++ le_occ_visits suffix ++ [(i,s)]) visits` by
    (qpat_x_assum `h = _` (fn eq =>
       qpat_assum `LIST_REL _ (le_occ_visits h ++ _) _` (mp_tac o REWRITE_RULE [eq])) >>
     SIMP_TAC (srw_ss()) [o2HistoryTraceBridgeTheory.le_occ_visits_append,
       o2HistoryTraceBridgeTheory.le_occ_visits_def, APPEND_ASSOC]) >>
  `EVERY (le_occ_nonexempt original) hist_pre` by
    (mp_tac (Q.INST [`fn` |-> `original`, `es` |-> `hist_pre`, `later` |-> `le_occ_visits suffix ++ [(i,s)]`,
       `pre` |-> `visits`, `rest` |-> `trace_rest`, `k` |-> `LENGTH (le_occ_visits hist_pre)`]
       le_occ_nonexempt_from_trace) >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >> simp[]) >>
  drule_all le_memory_predecessor_witness >> simp[]
QED
Finalise le_frozen_lattice_witness

Theorem le_frozen_lattice_sound_initial:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  sites = le_occ_site ctx.lctx_dfg original /\
  demanded = (\h _. demand_at (LENGTH (le_occ_visits h))) /\
  (!k key. demand_at k key ==> ?fuel vs.
    vs = frame_visits [] (trace_function fuel C original s0) /\ k < LENGTH vs /\
    le_key_demanded ctx vs k key /\ (!j. j < k ==> ~visit_exempt (EL j vs))) ==>
  le_frozen_lattice_sound C original original sites demanded
    ctx.lctx_addr_space (load_analyze ctx original) s0
Proof
  strip_tac >> match_mp_tac le_frozen_lattice_sound_from_witness >>
  conj_tac >- first_assum ACCEPT_TAC >>
  mp_tac le_frozen_lattice_witness >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

Theorem le_frozen_unrooted_lattice_sound_initial:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = SOME s0.vs_current_bb ==>
  le_frozen_lattice_sound C fn fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space (load_analyze ctx fn) s0
Proof
  strip_tac >>
  simp[le_frozen_lattice_sound_def, SF ETA_ss] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> gvs[SF ETA_ss] >>
  qpat_x_assum `wf_function fn` (fn wf =>
    assume_tac (MATCH_MP (Q.INST [`ctx` |-> `ctx`]
      le_analyze_accumulating_fixpoint) wf) >> assume_tac wf)
  >- (drule_all le_occ_prefix_singleton_current_structural >> strip_tac >>
      drule_all le_occ_prefix_singleton_available_structural >> simp[])
  >- (rename1 `join.bb_label = find_join_block (cfg_analyze fn) {} s.vs_current_bb` >>
      `find_join_block (cfg_analyze fn) {} s.vs_current_bb = join.bb_label` by simp[] >>
      `!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label` by metis_tac[] >>
      drule_all le_occ_latest_join_source_read >> simp[]) >>
  drule_all le_occ_prefix_phi_predecessor >> strip_tac >>
  `prev.bb_label = t.vs_current_bb` by metis_tac[lookup_block_label] >>
  rename1 `FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) pred))
    key = SOME [op]` >>
  `FLOOKUP (unwrap_load_lattice
      (df_boundary NONE (load_analyze ctx fn) t.vs_current_bb)) key = SOME [op]` by fs[] >>
  drule_all le_occ_prefix_exit_singleton_value_structural >> simp[]
QED

Theorem le_padded_exec_key_read_at:
  padded_exec_equiv G s t /\
  (!v. key = LK_Op (Var v) ==> v NOTIN G) /\
  (!ml aid. key = LK_Loc ml /\ ml.ml_alloca = SOME (Allocation aid) ==>
     sites' aid = sites aid) ==>
  le_key_read_at sites' space key t = le_key_read_at sites space key s
Proof
  strip_tac >>
  `le_key_address_at sites' space key t = le_key_address_at sites space key s` by
    (Cases_on `key`
     >- (simp[le_key_address_at_def] >>
         rename1 `eval_operand op t` >>
         `eval_operand op t = eval_operand op s` suffices_by simp[] >>
         irule le_padded_operand_agreement >>
         fs[padded_exec_equiv_def] >> metis_tac[]) >>
     irule le_key_address_at_same_location >> metis_tac[]) >>
  simp[le_key_read_at_def] >>
  Cases_on `le_key_address_at sites space key s` >> simp[] >>
  Cases_on `space` >> simp[le_read_address_def]
  >- metis_tac[padded_exec_equiv_mload] >>
  fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality,
     sload_def, contract_storage_def, tload_def, contract_transient_def]
QED

Theorem le_padded_exec_key_read:
  padded_exec_equiv G s t /\
  (!v. key = LK_Op (Var v) ==> v NOTIN G) ==>
  le_key_read space key t = le_key_read space key s
Proof
  strip_tac >>
  `t.vs_allocas = s.vs_allocas` by
    fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality] >>
  `le_key_read_at (FLOOKUP t.vs_allocas) space key t =
   le_key_read_at (FLOOKUP s.vs_allocas) space key s` by
    (irule le_padded_exec_key_read_at >> simp[] >> qexists `G` >> simp[]) >>
  pop_assum (ACCEPT_TAC o REWRITE_RULE [le_key_read_at_allocas])
QED

Triviality le_occ_prefix_suffix_operand:
  le_occ_prefix C fn s0 (pre ++ e::suffix) i s /\
  (!v. op = Var v ==> EVERY (\q. v NOTIN le_occ_writes q) suffix) ==>
  eval_operand op s = eval_operand op (le_occ_post e)
Proof
  Cases_on `op` >> simp[eval_operand_def] >> strip_tac
  >- (match_mp_tac le_occ_prefix_suffix_lookup >> metis_tac[]) >>
  metis_tac[le_occ_prefix_suffix_label, eval_operand_def]
QED

Theorem le_frozen_aligned_homogeneous_generator:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME vs /\
  vs <> [] /\ EVERY (\op. normalize_operand graph [] op = r) vs ==>
  ?pre ob n fuel u t suffix gen w.
    oes = pre ++ StepOcc ob n fuel u t :: suffix /\
    le_transfer_generates ctx (EL n ob.bb_instructions) key gen /\
    normalize_operand graph [] gen = r /\
    eval_operand gen t = SOME w /\ eval_operand r s = SOME w /\
    EVERY (le_homogeneous_retained_occ ctx original graph key r) suffix
Proof
  strip_tac >>
  drule_all le_occ_prefix_homogeneous_suffix >> strip_tac >>
  rename1 `le_transfer_generates ctx (EL n ob.bb_instructions) key op` >>
  qpat_x_assum `oes = _` SUBST_ALL_TAC >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  simp[LIST_REL_SPLIT1, LIST_REL_CONS1, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `es = _` (assume_tac o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  rename1 `es = live_pre ++ live_gen::live_suffix` >>
  qpat_x_assum `es = _` SUBST_ALL_TAC >>
  namedCases_on `live_gen` ["bb k f p q", "bb p q"] >>
  qpat_x_assum `le_frozen_occ_coordinates _ _ (StepOcc _ _ _ _ _) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [le_frozen_occ_coordinates_def]) >>
  qpat_x_assum `padded_exec_equiv G (le_occ_post (StepOcc _ _ _ _ _)) _`
    (assume_tac o REWRITE_RULE [le_occ_post_def]) >>
  `MEM (EL n ob.bb_instructions) ob.bb_instructions` by simp[EL_MEM] >>
  `eval_operand op q = eval_operand op t` by suspend "value" >>
  `eval_operand (normalize_operand graph [] op) q = eval_operand op q` by suspend "copy" >>
  `eval_operand r s = eval_operand r q` by suspend "suffix" >>
  `?w. eval_operand op t = SOME w` by suspend "generated" >>
  qexistsl [`pre`, `ob`, `n`, `fuel`, `u`, `t`, `suffix`, `op`, `w`] >>
  simp[] >> metis_tac[]
QED

Resume le_frozen_aligned_homogeneous_generator[value]:
  irule EQ_SYM >> irule (Q.INST [`V` |-> `G`] le_padded_operand_agreement) >> simp[] >>
  rpt strip_tac >> fs[padded_exec_equiv_def, IN_DISJOINT] >>
  metis_tac[le_generating_var_source]
QED

Resume le_frozen_aligned_homogeneous_generator[copy]:
  `MEM (StepOcc bb k f p q) (live_pre ++ StepOcc bb k f p q :: live_suffix)` by simp[] >>
  qpat_assum `!ob bb. MEM ob original.fn_blocks /\ _ ==> _`
    (qspecl_then [`ob`, `bb`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `!k. k < LENGTH ob.bb_instructions ==> _`
    (qspec_then `n` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  irule le_frozen_generator_copy_normalize_post >> metis_tac[]
QED

Resume le_frozen_aligned_homogeneous_generator[suffix]:
  `!v. r = Var v ==> EVERY (\e. v NOTIN le_occ_writes e) live_suffix` by
    suspend "suffix_writes" >>
  drule_all le_occ_prefix_suffix_operand >> simp[le_occ_post_def]
QED

Resume le_frozen_aligned_homogeneous_generator[suffix_writes]:
  rpt gen_tac >> strip_tac >> fs[EVERY_EL, LIST_REL_EL_EQN] >>
  gen_tac >> strip_tac >> rename1 `j < LENGTH live_suffix` >>
  irule le_frozen_homogeneous_occ_value_no_write >>
  simp[] >>
  qexistsl [`ctx`, `EL j suffix`, `fn`, `graph`, `key`, `original`] >>
  metis_tac[]
QED
Resume le_frozen_aligned_homogeneous_generator[generated]:
  `MEM (StepOcc ob n fuel u t) (pre ++ StepOcc ob n fuel u t :: suffix)` by simp[] >>
  `le_occ_valid C original (StepOcc ob n fuel u t)` by metis_tac[le_occ_prefix_member] >>
  `step_inst fuel C (EL n ob.bb_instructions) u = OK t` by fs[le_occ_valid_def] >>
  drule_all le_configured_generation_evaluates_address >> strip_tac >>
  `eval_operand (HD (EL n ob.bb_instructions).inst_operands) u = SOME (n2w (w2n w))` by
    simp[] >>
  metis_tac[le_generator_value_at_address, wordsTheory.w2n_lt]
QED

Finalise le_frozen_aligned_homogeneous_generator

Triviality le_occ_homogeneous_generated_read_at:
  le_occ_prefix C fn s0 h i s /\
  h = pre ++ StepOcc bb n k u t :: mid /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
  EVERY (le_homogeneous_retained_occ ctx fn graph key r) mid /\
  eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME (n2w a) /\
  a < dimword (:256) /\
  le_key_address_at before ctx.lctx_addr_space key
    (le_occ_after (StepOcc bb n k u t)) = SOME a /\
  (!ml aid. key = LK_Loc ml /\ ml.ml_alloca = SOME (Allocation aid) ==>
    after aid = before aid) /\
  EVERY (le_occ_keeps ctx.lctx_addr_space a) mid ==>
  le_key_read_at after ctx.lctx_addr_space key s = eval_operand gen t
Proof
  strip_tac >>
  qabbrev_tac `g = StepOcc bb n k u t` >>
  `MEM g h` by simp[] >>
  `le_occ_valid C fn g` by metis_tac[le_occ_prefix_member] >>
  `step_inst k C (EL n bb.bb_instructions) u = OK t` by
    fs[Abbr `g`, le_occ_valid_def] >>
  drule_all le_generator_value_at_address >> strip_tac >>
  `!x. key = LK_Op (Var x) ==> EVERY (\q. x NOTIN le_occ_writes q) mid` by
    (rpt strip_tac >> simp[EVERY_MEM] >> rpt strip_tac >>
     `MEM q h` by simp[] >>
     `le_homogeneous_retained_occ ctx fn graph key r q` by fs[EVERY_MEM] >>
     metis_tac[le_homogeneous_occ_key_no_write]) >>
  `le_key_address_at after ctx.lctx_addr_space key s = SOME a` by
    (irule EQ_TRANS >> irule_at Any le_occ_prefix_kept_key_address >>
     qexistsl [`before`, `s0`, `pre`, `mid`, `i`, `g`, `fn`, `C`] >>
     simp[] >> metis_tac[]) >>
  `h = (pre ++ [g]) ++ mid` by simp[APPEND_ASSOC] >>
  `s = le_occ_after (LAST h)` by
    (`h <> []` by simp[] >> metis_tac[le_occ_prefix_chain, le_occ_chain_end]) >>
  mp_tac (Q.INST [`pre` |-> `pre ++ [g]`, `rest` |-> `mid`, `ext` |-> `[]`,
    `space` |-> `ctx.lctx_addr_space`, `a` |-> `a`] le_occ_keeps_read) >>
  simp[GSYM (ASSUME ``h = (pre ++ [g]) ++ mid``), LAST_APPEND_CONS] >>
  simp[le_key_read_at_def] >>
  fs[Abbr `g`, le_read_address_occ_after, le_occ_post_def]
QED

Theorem le_occ_homogeneous_read_at:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ le_sites_ok C fn s0 /\
  FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok fn R /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ wf_alias_sets ctx.lctx_aliases /\
  le_occ_prefix C fn s0 h i s /\ EVERY (le_occ_nonexempt fn) h /\
  h = pre ++ StepOcc bb n k u t :: mid /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
    s.vs_current_bb s.vs_inst_idx)) key = SOME ops /\
  EVERY (le_homogeneous_retained_occ ctx fn graph key r) mid /\
  (ctx.lctx_addr_space = AddrSp_Memory ==> ?fuel vs.
    vs = frame_visits [] (trace_function fuel C fn s0) /\
    LENGTH (le_occ_visits h) < LENGTH vs /\
    le_key_demanded ctx vs (LENGTH (le_occ_visits h)) key /\
    (!j. j < LENGTH (le_occ_visits h) ==> ~visit_exempt (EL j vs))) ==>
  le_key_read_at (le_occ_site ctx.lctx_dfg fn h s)
    ctx.lctx_addr_space key s = eval_operand gen t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `EVERY (le_retained_key_occ ctx fn key (\op. normalize_operand graph [] op = r)) mid` by
    (fs[EVERY_MEM] >> rpt strip_tac >> first_x_assum drule >>
     Cases_on `e` >> simp[le_homogeneous_retained_occ_def, le_retained_key_occ_def]) >>
  qabbrev_tac `g = StepOcc bb n k u t` >>
  qabbrev_tac `ml = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key` >>
  qabbrev_tac `sites = le_occ_site ctx.lctx_dfg fn` >>
  `?w. eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w /\
    le_key_address_at (sites (pre ++ [g]) (le_occ_after g))
      ctx.lctx_addr_space key (le_occ_after g) = SOME (w2n w) /\
    (!aid. ml.ml_alloca = SOME (Allocation aid) ==>
      sites h s aid = sites (pre ++ [g]) (le_occ_after g) aid) /\
    EVERY (le_occ_keeps ctx.lctx_addr_space (w2n w)) mid` by
    (Cases_on `ctx.lctx_addr_space = AddrSp_Memory`
     >- suspend "memory" >>
     suspend "nonmemory") >>
  match_mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `s0` |-> `s0`, `h` |-> `h`,
    `pre` |-> `pre`, `mid` |-> `mid`, `i` |-> `i`, `graph` |-> `graph`,
    `r` |-> `r`, `u` |-> `u`, `a` |-> `w2n (w : 256 word)`,
    `before` |-> `sites (pre ++ [g]) (le_occ_after g)`]
    le_occ_homogeneous_generated_read_at) >>
  simp[wordsTheory.w2n_lt, Abbr `g`, Abbr `ml`, load_key_to_memloc_def] >>
  metis_tac[load_key_to_memloc_def]
QED

Resume le_occ_homogeneous_read_at[memory]:
  qpat_x_assum `ctx.lctx_addr_space = AddrSp_Memory ==> _`
    (qx_choosel_then [`fuel`, `vs`] (map_every assume_tac o CONJUNCTS) o
      C MATCH_MP (ASSUME ``ctx.lctx_addr_space = AddrSp_Memory``)) >>
  drule_all le_occ_prefix_demand_trace >>
  disch_then (qx_choosel_then [`m`, `ws`, `visits`, `rest`] (map_every assume_tac o CONJUNCTS)) >>
  `le_dyn_rooted fn ws` by
    (`!inst out rest. MEM inst (fn_insts fn) /\
        (inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
        inst.inst_outputs = out::rest ==> out IN R` by metis_tac[] >>
     mp_tac (Q.INST [`fn` |-> `fn`, `s` |-> `s0`] le_dyn_rooted_trace) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`m`, `C`] mp_tac) >>
     metis_tac[loadElimDynArithTheory.le_dyn_arith_ok_from_affine]) >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `s0` |-> `s0`, `i` |-> `i`,
    `s` |-> `s`, `h` |-> `h`, `pre` |-> `pre`, `mid` |-> `mid`,
    `g` |-> `g`, `gen` |-> `gen`, `ops` |-> `ops`,
    `vs` |-> `ws`, `fuel` |-> `m`, `accept` |-> `\op. normalize_operand graph [] op = r`,
    `ml` |-> `ml`, `trace_rest` |-> `rest`] le_occ_memory_generated_range_kept) >>
  impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC,
    fs[Abbr `g`, Abbr `ml`] >> metis_tac[]]) >>
  disch_then (qx_choose_then `w` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `w` >> gvs[Abbr `sites`]
QED

Resume le_occ_homogeneous_read_at[nonmemory]:
  `MEM (StepOcc bb n k u t) h` by fs[Abbr `g`] >>
  `le_occ_valid C fn (StepOcc bb n k u t)` by metis_tac[le_occ_prefix_member] >>
  `step_inst k C (EL n bb.bb_instructions) u = OK t` by fs[le_occ_valid_def] >>
  drule_all le_configured_generation_evaluates_address >> strip_tac >>
  `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  `!inst v rest.
    MEM inst (fn_insts fn) /\ MEM inst.inst_opcode le_nonmemory_opcodes /\
    inst.inst_operands = Var v :: rest ==> v NOTIN pointer_derived_vars fn R` by
    fs[non_mem_addr_ok_def] >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `s0` |-> `s0`, `i` |-> `i`,
    `pre` |-> `pre`, `mid` |-> `mid`, `u` |-> `u`, `t` |-> `t`, `fuel` |-> `k`,
    `accept` |-> `\op. normalize_operand graph [] op = r`] le_nonmemory_generated_range_kept) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qpat_assum `h = pre ++ g :: mid`
      (fn th => qpat_assum `le_occ_prefix C fn s0 h i s`
        (mp_tac o PURE_REWRITE_RULE [th])) >>
    simp[Abbr `g`]) >>
  strip_tac >>
  qexists_tac `w` >> simp[Abbr `ml`] >>
  `le_key_address_at (sites (pre ++ [g]) (le_occ_after g)) ctx.lctx_addr_space key t =
    SOME (w2n w)` by (irule le_unrooted_generator_key_address >> metis_tac[]) >>
  `le_occ_post g = t` by simp[Abbr `g`, le_occ_post_def] >>
  simp[le_key_address_at_occ_after]
QED

Finalise le_occ_homogeneous_read_at

Theorem le_occ_present_operand_key_address:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  le_occ_prefix C fn s0 h i s /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
    s.vs_current_bb s.vs_inst_idx)) (LK_Op addr) = SOME ops /\
  ops <> [] ==>
  ?w. eval_operand addr s = SOME w
Proof
  strip_tac >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  drule le_occ_prefix_generation_suffix >>
  disch_then (qspecl_then [`ctx`, `LK_Op addr`, `ops`, `\_. T`] mp_tac) >>
  simp[] >> strip_tac >>
  `MEM (StepOcc bb n fuel u t) h` by simp[] >>
  `le_occ_valid C fn (StepOcc bb n fuel u t)` by metis_tac[le_occ_prefix_member] >>
  `step_inst fuel C (EL n bb.bb_instructions) u = OK t` by fs[le_occ_valid_def] >>
  `le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u` by
    metis_tac[le_occ_step_operands_valid] >>
  `!x. LK_Op addr = LK_Op (Var x) ==> ~MEM x (EL n bb.bb_instructions).inst_outputs` by
    (drule_all le_occ_step_static >> strip_tac >> metis_tac[le_generator_key_output_separate]) >>
  mp_tac (Q.INST [`sites` |-> `\_ : num. NONE : (num # num) option`,
    `inst` |-> `EL n bb.bb_instructions`, `s` |-> `u`, `key` |-> `LK_Op addr`]
    le_configured_generation_address_at) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  `!x. LK_Op addr = LK_Op (Var x) ==> EVERY (\q. x NOTIN le_occ_writes q) suffix` by
    suspend "key" >>
  `le_key_address_at (\_ : num. NONE : (num # num) option) ctx.lctx_addr_space (LK_Op addr) s =
    le_key_address_at (\_ : num. NONE : (num # num) option) ctx.lctx_addr_space (LK_Op addr)
      (le_occ_after (StepOcc bb n fuel u t))` by
    (irule le_occ_prefix_kept_key_address >> simp[] >>
     qexistsl [`C`, `fn`, `i`, `suffix`, `pre`, `s0`] >> simp[] >>
     qpat_assum `h = _` (fn eq =>
       qpat_assum `le_occ_prefix C fn s0 h i s` (mp_tac o PURE_REWRITE_RULE [eq])) >>
     PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  qpat_x_assum `le_key_address_at _ _ _ _ = le_key_address_at _ _ _ _` mp_tac >>
  PURE_REWRITE_TAC[le_key_address_at_occ_after, le_occ_post_def] >>
  gvs[le_key_address_at_def]
QED

Resume le_occ_present_operand_key_address[key]:
  rpt strip_tac >> simp[EVERY_MEM] >> gen_tac >> disch_tac >>
  `MEM q h` by simp[] >>
  `le_retained_key_occ ctx fn (LK_Op (Var x)) (\_. T) q` by fs[EVERY_MEM] >>
  irule le_present_occ_key_no_write >>
  qexistsl [`C`, `ctx`, `h`, `fn`, `i`, `s`, `s0`] >>
  simp[] >> conj_tac >>
  rpt strip_tac >> gvs[le_retained_key_occ_def] >> metis_tac[]
QED

Finalise le_occ_present_operand_key_address

Triviality le_frozen_generated_key_address_at:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ le_configured_context ctx /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  (!v. HD i.inst_operands = Var v ==> v IN names) /\
  (!v. key = LK_Op (Var v) ==> v IN names) /\
  le_transfer_generates (ctx with lctx_dfg := live) i key gen /\
  eval_operand (HD i.inst_operands) s = SOME a /\
  (!ml. key = LK_Loc ml ==>
    le_location_range site ml (w2n a) (addr_space_word_scale ctx.lctx_addr_space)) ==>
  le_key_address_at site ctx.lctx_addr_space key s = SOME (w2n a)
Proof
  strip_tac >>
  Cases_on `key`
  >- (rename1 `le_transfer_generates _ _ (LK_Op key_op) _` >>
      `normalize_operand live [] (HD i.inst_operands) = key_op` by
        (drule le_configured_generation_operand_key >> simp[]) >>
      `normalize_operand live [] (HD i.inst_operands) =
        normalize_operand graph [] (HD i.inst_operands)` by
        (irule le_phi_sink_normalize_present >> metis_tac[]) >>
      `i.inst_opcode <> PHI /\ MEM (HD i.inst_operands) i.inst_operands` by
        (qpat_assum `le_transfer_generates _ _ _ _`
          (mp_tac o REWRITE_RULE [le_transfer_generates_def]) >>
         strip_tac >> gvs[le_configured_context_def, memory_config_def, storage_config_def,
           transient_config_def, dload_config_def, calldataload_config_def]) >>
      `eval_operand (normalize_operand graph [] (HD i.inst_operands)) s = SOME a` by
        metis_tac[le_occ_operand_copy_normalize] >>
      gvs[le_key_address_at_def]) >>
  irule le_fixed_range_key_address >> simp[] >>
  qpat_x_assum `le_transfer_generates _ _ _ _` mp_tac >>
  simp[le_transfer_generates_def] >> strip_tac >>
  gvs[load_get_read_key_def, load_get_write_key_def, AllCaseEqs()]
QED

Theorem le_frozen_present_address_value:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  padded_exec_equiv H os s /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  (!v. key = LK_Op (Var v) ==> v IN names /\ v NOTIN H) /\
  (!v. HD i.inst_operands = Var v ==> v IN names) /\
  le_transfer_generates (ctx with lctx_dfg := live) i key gen /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME ops /\ ops <> [] ==>
  ?w. eval_operand (HD i.inst_operands) s = SOME w
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `le_configured_context (ctx with lctx_dfg := live)` by fs[le_configured_context_def] >>
  `i.inst_opcode <> PHI /\ MEM (HD i.inst_operands) i.inst_operands` by
    (qpat_assum `le_transfer_generates _ _ _ _` (mp_tac o REWRITE_RULE [le_transfer_generates_def]) >>
     strip_tac >> gvs[le_configured_context_def, memory_config_def, storage_config_def,
       transient_config_def, dload_config_def, calldataload_config_def]) >>
  Cases_on `key`
  >- suspend "operand" >>
  suspend "location"
QED

Resume le_frozen_present_address_value[operand]:
  rename1 `le_transfer_generates _ _ (LK_Op key_op) _` >>
  `normalize_operand live [] (HD i.inst_operands) = key_op` by
    (drule le_configured_generation_operand_key >> simp[]) >>
  `eval_operand key_op os = eval_operand key_op s` by
    (match_mp_tac (Q.INST [`V` |-> `H`] le_padded_operand_agreement) >>
     fs[padded_exec_equiv_def] >> metis_tac[]) >>
  `normalize_operand live [] (HD i.inst_operands) =
    normalize_operand graph [] (HD i.inst_operands)` by
    (irule le_phi_sink_normalize_present >> metis_tac[]) >>
  `eval_operand (normalize_operand graph [] (HD i.inst_operands)) s =
    eval_operand (HD i.inst_operands) s` by
    (irule le_occ_operand_copy_normalize >> fs[fn_entry_state_def] >> metis_tac[]) >>
  drule_all le_occ_present_operand_key_address >> metis_tac[]
QED

Resume le_frozen_present_address_value[location]:
  rename1 `le_transfer_generates _ _ (LK_Loc ml) _` >>
  `ml = operand_to_memloc live ctx.lctx_bp ctx.lctx_addr_space (HD i.inst_operands)` by
    (drule_all (Q.INST [`ctx` |-> `ctx with lctx_dfg := live`] le_configured_generation_location) >>
     simp[]) >>
  Cases_on `HD i.inst_operands` >> simp[eval_operand_def]
  >- (rename1 `HD i.inst_operands = Var v` >>
      drule le_occ_prefix_active >> strip_tac >>
      drule_all le_active_inst_lookup >> strip_tac >>
      `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
      `fn_reachable fn bb.bb_label /\ MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
        metis_tac[le_occ_prefix_reachable, lookup_block_MEM, EL_MEM] >>
      `def_available_at fn bb (SOME i) v` by
        (irule le_reachable_ssa_ordinary_available >> metis_tac[]) >>
      drule_all le_occ_available_value >> simp[]) >>
  qpat_x_assum `le_transfer_generates _ _ _ _` (mp_tac o REWRITE_RULE [le_transfer_generates_def]) >>
  simp[] >> strip_tac
  >- (drule_all le_configured_load_opcode >> strip_tac >>
      Cases_on `i.inst_opcode = DLOAD` >- gvs[load_get_read_key_def, use_memloc_for_read_def] >>
      `MEM (i.inst_opcode,ctx.lctx_addr_space)
        [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage); (TLOAD,AddrSp_Transient);
         (CALLDATALOAD,AddrSp_Calldata)]` by fs[] >>
      drule_all le_configured_read_location >> disch_then (qspecl_then [`ctx.lctx_bp`, `live`] assume_tac) >>
      gvs[load_get_read_key_def, bp_segment_from_ops_def, ml_is_fixed_def, ml_undefined_def,
        AllCaseEqs()]) >>
  drule_all le_configured_store_opcode >> strip_tac >>
  drule_all le_configured_write_location >> disch_then (qspecl_then [`ctx.lctx_bp`, `live`] assume_tac) >>
  gvs[load_get_write_key_def, bp_segment_from_ops_def, ml_is_fixed_def, ml_undefined_def,
    AllCaseEqs()]
QED

Finalise le_frozen_present_address_value

Theorem le_frozen_aligned_homogeneous_value:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME vs /\
  vs <> [] /\ EVERY (\op. normalize_operand graph [] op = r) vs ==>
  ?w. le_key_read ctx.lctx_addr_space key s = SOME w /\ eval_operand r s = SOME w
Proof
  strip_tac >>
  `!bb n fuel u t. MEM (StepOcc bb n fuel u t) oes ==>
    le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u` by
    metis_tac[le_occ_step_operands_valid] >>
  drule_all le_occ_prefix_homogeneous_generator_value >> strip_tac >>
  rename1 `le_transfer_generates ctx (EL n ob.bb_instructions) key op` >>
  qpat_x_assum `oes = _` SUBST_ALL_TAC >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  simp[LIST_REL_SPLIT1, LIST_REL_CONS1, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `es = _` (assume_tac o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  rename1 `es = live_pre ++ live_gen::live_suffix` >>
  qpat_x_assum `es = _` SUBST_ALL_TAC >>
  namedCases_on `live_gen` ["bb k f p q", "bb p q"] >>
  qpat_x_assum `le_frozen_occ_coordinates _ _ (StepOcc _ _ _ _ _) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [le_frozen_occ_coordinates_def]) >>
  qpat_x_assum `padded_exec_equiv G (le_occ_post (StepOcc _ _ _ _ _)) _`
    (assume_tac o REWRITE_RULE [le_occ_post_def]) >>
  `MEM (EL n ob.bb_instructions) ob.bb_instructions` by simp[EL_MEM] >>
  `!v. key = LK_Op (Var v) ==> v NOTIN G` by suspend "key" >>
  `eval_operand op q = eval_operand op t` by suspend "value" >>
  `eval_operand (normalize_operand graph [] op) q = eval_operand op q` by suspend "copy" >>
  `le_key_read ctx.lctx_addr_space key s = le_key_read ctx.lctx_addr_space key os` by
    metis_tac[le_padded_exec_key_read] >>
  `eval_operand r s = eval_operand r q` by suspend "suffix" >>
  metis_tac[]
QED

Resume le_frozen_aligned_homogeneous_value[key]:
  rpt strip_tac >> gvs[] >>
  `def_available_at original ob (SOME (EL n ob.bb_instructions)) v` by
    (irule le_generator_key_variable_available >> metis_tac[]) >>
  `MEM v (fn_all_vars original)` by
    (fs[def_available_at_def] >> metis_tac[inst_output_in_fn_all_vars]) >>
  fs[IN_DISJOINT] >> metis_tac[]
QED

Resume le_frozen_aligned_homogeneous_value[value]:
  irule EQ_SYM >> irule (Q.INST [`V` |-> `G`] le_padded_operand_agreement) >> simp[] >>
  rpt strip_tac >> fs[padded_exec_equiv_def, IN_DISJOINT] >>
  metis_tac[le_generating_var_source]
QED

Resume le_frozen_aligned_homogeneous_value[copy]:
  `MEM (StepOcc bb k f p q) (live_pre ++ StepOcc bb k f p q :: live_suffix)` by simp[] >>
  qpat_assum `!ob bb. MEM ob original.fn_blocks /\ _ ==> _`
    (qspecl_then [`ob`, `bb`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `!k. k < LENGTH ob.bb_instructions ==> _`
    (qspec_then `n` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  irule le_frozen_generator_copy_normalize_post >> metis_tac[]
QED

Resume le_frozen_aligned_homogeneous_value[suffix]:
  `!v. r = Var v ==> EVERY (\e. v NOTIN le_occ_writes e) live_suffix` by
    suspend "suffix_writes" >>
  drule_all le_occ_prefix_suffix_operand >> simp[le_occ_post_def]
QED

Resume le_frozen_aligned_homogeneous_value[suffix_writes]:
  rpt gen_tac >> strip_tac >> fs[EVERY_EL, LIST_REL_EL_EQN] >>
  gen_tac >> strip_tac >> rename1 `j < LENGTH live_suffix` >>
  irule le_frozen_homogeneous_occ_value_no_write >>
  simp[] >>
  qexistsl [`ctx`, `EL j suffix`, `fn`, `graph`, `key`, `original`] >>
  metis_tac[]
QED
Finalise le_frozen_aligned_homogeneous_value

Theorem le_frozen_aligned_homogeneous_current:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME vs /\
  vs <> [] /\ EVERY (\op. normalize_operand graph [] op = r) vs ==>
  le_key_read ctx.lctx_addr_space key s = eval_operand r s
Proof
  strip_tac >> drule_all le_frozen_aligned_homogeneous_value >> metis_tac[]
QED

Theorem le_frozen_aligned_singleton_current:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  le_frozen_lattice_sound C original original osites odemanded ctx.lctx_addr_space
    (load_analyze ctx original) os0 /\
  le_occ_prefix C original os0 oes oi os /\
  lookup_block os.vs_current_bb original.fn_blocks = SOME ob /\
  os.vs_inst_idx <= LENGTH ob.bb_instructions /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  osites oes os = site /\ odemanded oes os key /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME [op] ==>
  ?w. le_key_read_at site ctx.lctx_addr_space key s = SOME w /\ eval_operand op s = SOME w
Proof
  strip_tac >>
  `MEM ob original.fn_blocks /\ ob.bb_label = os.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `fn_reachable original ob.bb_label` by metis_tac[le_occ_prefix_reachable] >>
  `!v. key = LK_Op (Var v) ==> v NOTIN G` by
    (rpt strip_tac >>
     `MEM v (fn_all_vars original)` by
       (irule le_frozen_point_key_var_source >> simp[] >>
        qexistsl [`ob`, `ctx`, `os.vs_inst_idx`, `[op]`] >> gvs[]) >>
     fs[IN_DISJOINT] >> metis_tac[]) >>
  `!v. op = Var v ==> v NOTIN G` by
    (rpt strip_tac >>
     `MEM v (fn_all_vars original)` by
       (irule le_analyze_point_var_source >> simp[] >>
        qexistsl [`ob`, `ctx`, `key`, `os.vs_current_bb`, `os.vs_inst_idx`, `[op]`] >>
        simp[]) >>
     fs[IN_DISJOINT] >> metis_tac[]) >>
  `eval_operand op os = eval_operand op s` by
    (irule le_padded_operand_agreement >> fs[padded_exec_equiv_def] >> metis_tac[]) >>
  `le_key_read_at site ctx.lctx_addr_space key s =
   le_key_read_at (osites oes os) ctx.lctx_addr_space key os` by
    (irule le_padded_exec_key_read_at >> simp[] >> qexists `G` >> metis_tac[]) >>
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT1 o REWRITE_RULE [le_frozen_lattice_sound_def]) >>
  disch_then (qspecl_then [`oes`, `oi`, `os`, `ob`, `ob`, `os.vs_inst_idx`, `key`, `op`] mp_tac) >>
  simp[SF ETA_ss]
QED

Triviality le_frozen_occ_coordinates_trans:
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  (!bb tb. MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions) /\
  le_frozen_occ_coordinates original fn oe e /\ le_frozen_occ_coordinates fn out e te ==>
  le_frozen_occ_coordinates original out oe te
Proof
  namedCases_on `oe` ["ob n ko os ot", "ob os ot"] >>
  namedCases_on `e` ["bb j ks s t", "bb s t"] >>
  namedCases_on `te` ["tb k kt ts tt", "tb ts tt"] >>
  simp[le_frozen_occ_coordinates_def] >> rpt strip_tac >>
  `LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
   LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by metis_tac[] >>
  decide_tac
QED

Theorem le_frozen_aligned_history_trans:
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  (!bb tb. MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions) /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  LIST_REL (\e te. le_frozen_occ_coordinates fn out e te /\
    padded_exec_equiv H (le_occ_post e) (le_occ_post te)) es tes ==>
  LIST_REL (\oe te. le_frozen_occ_coordinates original out oe te /\
    padded_exec_equiv (G UNION H) (le_occ_post oe) (le_occ_post te)) oes tes
Proof
  simp[LIST_REL_EL_EQN] >> strip_tac >> simp[] >>
  qx_gen_tac `idx` >> strip_tac >>
  qpat_x_assum `!n. _ ==> le_frozen_occ_coordinates original fn _ _ /\ _`
    (qspec_then `idx` mp_tac) >>
  qpat_x_assum `!n. _ ==> le_frozen_occ_coordinates fn out _ _ /\ _`
    (qspec_then `idx` mp_tac) >>
  simp[] >> rpt strip_tac
  >- (irule le_frozen_occ_coordinates_trans >> qexistsl [`EL idx es`, `fn`] >> simp[]) >>
  irule padded_exec_equiv_trans >> qexists `le_occ_post (EL idx es)` >>
  conj_tac >> irule le_padded_exec_widen >> metis_tac[SUBSET_UNION]
QED

Theorem le_frozen_aligned_store_test_value_at:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original os0 /\ le_sites_ok C original os0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  EVERY (le_occ_nonexempt original) oes /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME vs /\
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  i.inst_opcode <> PHI /\ MEM value i.inst_operands /\
  (!v. value = Var v ==> v IN names) /\
  (!v. MEM (Var v) vs ==> v IN names) /\
  vs <> [] /\ EVERY (\a. case (a,value) of
    (Var _,Var _) => normalize_operand live [] a = normalize_operand live [] value
    | _ => a = value) vs /\
  (!w. ctx.lctx_addr_space = AddrSp_Memory /\ eval_operand value s = SOME w ==>
    ?fuel trace. trace = frame_visits [] (trace_function fuel C original os0) /\
      LENGTH (le_occ_visits oes) < LENGTH trace /\
      le_key_demanded ctx trace (LENGTH (le_occ_visits oes)) key /\
      (!j. j < LENGTH (le_occ_visits oes) ==> ~visit_exempt (EL j trace))) ==>
  ?w. le_key_read_at (le_occ_site ctx.lctx_dfg original oes os)
        ctx.lctx_addr_space key s = SOME w /\ eval_operand value s = SOME w
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (\a. normalize_operand graph [] a = normalize_operand graph [] value) vs` by
    (irule le_copy_graph_phi_sink_store_test >> metis_tac[]) >>
  `eval_operand (normalize_operand graph [] value) s = eval_operand value s` by
    (irule le_occ_operand_copy_normalize >> metis_tac[]) >>
  `fn_entry_label original = SOME os0.vs_current_bb` by fs[fn_entry_state_def] >>
  qpat_x_assum `wf_function original` (fn wf =>
    assume_tac wf >> assume_tac (MATCH_MP (Q.INST [`ctx` |-> `ctx`]
      le_analyze_accumulating_fixpoint) wf)) >>
  drule_all le_frozen_aligned_homogeneous_generator >>
  disch_then (qx_choosel_then [`pre`, `ob`, `n`, `fuel`, `u`, `t`,
    `suffix`, `gen`, `w`] (map_every assume_tac o CONJUNCTS)) >>
  `eval_operand value s = SOME w` by metis_tac[] >>
  `le_key_read_at (le_occ_site ctx.lctx_dfg original oes os) ctx.lctx_addr_space key os =
    eval_operand gen t` by
    (match_mp_tac (Q.INST [`fn` |-> `original`, `s0` |-> `os0`, `C` |-> `C`,
       `h` |-> `oes`, `i` |-> `oi`, `ops` |-> `vs`, `R` |-> `R`,
       `bb` |-> `ob`, `k` |-> `fuel`, `mid` |-> `suffix`,
       `graph` |-> `graph`, `r` |-> `normalize_operand graph [] value`]
       le_occ_homogeneous_read_at) >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  `!v. key = LK_Op (Var v) ==> v NOTIN G` by suspend "key" >>
  qexists_tac `w` >> simp[] >>
  `le_key_read_at (le_occ_site ctx.lctx_dfg original oes os) ctx.lctx_addr_space key s =
   le_key_read_at (le_occ_site ctx.lctx_dfg original oes os) ctx.lctx_addr_space key os` by
    metis_tac[le_padded_exec_key_read_at] >>
  metis_tac[]
QED

Resume le_frozen_aligned_store_test_value_at[key]:
  rpt strip_tac >>
  `MEM (StepOcc ob n fuel u t) oes` by simp[] >>
  drule_all le_occ_step_static >> strip_tac >>
  `MEM (EL n ob.bb_instructions) ob.bb_instructions` by simp[EL_MEM] >>
  `def_available_at original ob (SOME (EL n ob.bb_instructions)) v` by
    (irule le_generator_key_variable_available >> metis_tac[]) >>
  `MEM v (fn_all_vars original)` by
    (fs[def_available_at_def] >> metis_tac[inst_output_in_fn_all_vars]) >>
  fs[IN_DISJOINT] >> metis_tac[]
QED

Finalise le_frozen_aligned_store_test_value_at

Theorem le_frozen_aligned_store_test_value:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME vs /\
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  i.inst_opcode <> PHI /\ MEM value i.inst_operands /\
  (!v. value = Var v ==> v IN names) /\
  (!v. MEM (Var v) vs ==> v IN names) /\
  vs <> [] /\ EVERY (\a. case (a,value) of
    (Var _,Var _) => normalize_operand live [] a = normalize_operand live [] value
    | _ => a = value) vs ==>
  ?w. le_key_read ctx.lctx_addr_space key s = SOME w /\ eval_operand value s = SOME w
Proof
  strip_tac >>
  `EVERY (\a. normalize_operand graph [] a = normalize_operand graph [] value) vs` by
    (irule le_copy_graph_phi_sink_store_test >> metis_tac[]) >>
  `eval_operand (normalize_operand graph [] value) s = eval_operand value s` by
    (irule le_occ_operand_copy_normalize >> metis_tac[]) >>
  qpat_x_assum `wf_function original` (fn wf =>
    assume_tac wf >> assume_tac (MATCH_MP (Q.INST [`ctx` |-> `ctx`]
      le_analyze_accumulating_fixpoint) wf)) >>
  drule_all le_frozen_aligned_homogeneous_value >> simp[]
QED

Theorem le_frozen_aligned_store_test_current:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME vs /\
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  i.inst_opcode <> PHI /\ MEM value i.inst_operands /\
  (!v. value = Var v ==> v IN names) /\
  (!v. MEM (Var v) vs ==> v IN names) /\
  vs <> [] /\ EVERY (\a. case (a,value) of
    (Var _,Var _) => normalize_operand live [] a = normalize_operand live [] value
    | _ => a = value) vs ==>
  le_key_read ctx.lctx_addr_space key s = eval_operand value s
Proof
  strip_tac >> drule_all le_frozen_aligned_store_test_value >> metis_tac[]
QED

Triviality le_frozen_aligned_store_read:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  ctx.lctx_config.lc_store = SOME i.inst_opcode /\ inst_wf i /\
  load_elim_inst (ctx with lctx_dfg := live) selected
    (df_at NONE (load_analyze ctx original) os.vs_current_bb os.vs_inst_idx) i =
    mk_nop_inst i ==>
  ?addr value a w. i.inst_operands = [addr; value] /\ i.inst_outputs = [] /\
    eval_operand addr s = SOME a /\ eval_operand value s = SOME w /\
    le_read_address ctx.lctx_addr_space (w2n a) s = SOME w
Proof
  strip_tac >>
  `le_configured_context (ctx with lctx_dfg := live)` by fs[le_configured_context_def] >>
  `(ctx with lctx_dfg := live).lctx_config.lc_store = SOME i.inst_opcode` by simp[] >>
  drule_all (Q.INST [`ctx` |-> `ctx with lctx_dfg := live`] le_configured_store_nop_test) >>
  simp[] >> strip_tac >>
  drule_all le_configured_store_opcode >> strip_tac >>
  drule_all le_configured_store_outputs >> strip_tac >>
  qabbrev_tac `key = load_get_write_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i` >>
  `i.inst_opcode <> PHI /\ MEM addr i.inst_operands /\ MEM value i.inst_operands` by gvs[] >>
  `?bb. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (qpat_assum `le_occ_prefix C fn s0 es i s` (mp_tac o MATCH_MP le_occ_prefix_active) >>
     simp[active_inst_def] >> metis_tac[EL_MEM]) >>
  pop_assum strip_assume_tac >>
  `(!u. addr = Var u ==> u IN names) /\ (!u. value = Var u ==> u IN names)` by
    (rpt strip_tac >> fs[SUBSET_DEF] >>
     metis_tac[inst_operand_var_in_fn_all_vars]) >>
  `?ob. lookup_block os.vs_current_bb original.fn_blocks = SOME ob /\
    os.vs_inst_idx < LENGTH ob.bb_instructions` by suspend "origin" >>
  pop_assum strip_assume_tac >>
  `(!u. MEM (Var u) vs ==> u IN names) /\ (!u. key = LK_Op (Var u) ==> u IN names)` by
    suspend "names" >>
  `s0.vs_current_bb = os0.vs_current_bb` by metis_tac[optionTheory.SOME_11] >>
  `?w. le_key_read ctx.lctx_addr_space key s = SOME w /\ eval_operand value s = SOME w` by
    (mp_tac le_frozen_aligned_store_test_value >> simp[]) >>
  pop_assum strip_assume_tac >>
  `le_key_address ctx.lctx_addr_space key s = OPTION_MAP w2n (eval_operand addr s)` by
    (mp_tac le_frozen_visit_key_address_option >> simp[Abbr `key`]) >>
  Cases_on `eval_operand addr s` >> gvs[le_key_read_def]
QED

Resume le_frozen_aligned_store_read[origin]:
  qpat_assum `le_occ_prefix C original os0 oes oi os` (mp_tac o MATCH_MP le_occ_prefix_active) >>
  simp[active_inst_def] >> strip_tac >>
  qexists `bb'` >> simp[] >>
  metis_tac[MEM_lookup_block, wf_function_def, venomInstTheory.fn_labels_def]
QED

Resume le_frozen_aligned_store_read[names]:
  `MEM ob original.fn_blocks /\ ob.bb_label = os.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `fn_reachable original ob.bb_label` by metis_tac[le_occ_prefix_reachable] >>
  `os.vs_inst_idx <= LENGTH ob.bb_instructions` by simp[] >>
  conj_tac >> rpt strip_tac
  >- (`MEM u (fn_all_vars original)` by metis_tac[le_analyze_point_var_source] >>
      fs[SUBSET_DEF] >> metis_tac[]) >>
  `MEM u (fn_all_vars original)` by
    (irule le_frozen_point_key_var_source >> simp[] >>
     qexistsl [`ob`, `ctx`, `os.vs_inst_idx`, `vs`] >> gvs[]) >>
  fs[SUBSET_DEF] >> metis_tac[]
QED
Finalise le_frozen_aligned_store_read[local]

Theorem le_frozen_aligned_store_step:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  ctx.lctx_config.lc_store = SOME i.inst_opcode /\ inst_wf i /\
  padded_exec_equiv H s t /\ step_inst k C i s = OK s' /\
  load_elim_inst (ctx with lctx_dfg := live) selected
    (df_at NONE (load_analyze ctx original) os.vs_current_bb os.vs_inst_idx) i =
    mk_nop_inst i ==>
  ?t'. step_inst k C (mk_nop_inst i) t = OK t' /\
       padded_exec_equiv H s' t' /\
       s'.vs_current_bb = s.vs_current_bb /\
       s'.vs_prev_bb = s.vs_prev_bb /\ s'.vs_inst_idx = s.vs_inst_idx /\
       t'.vs_current_bb = t.vs_current_bb /\
       t'.vs_prev_bb = t.vs_prev_bb /\ t'.vs_inst_idx = t.vs_inst_idx
Proof
  strip_tac >>
  drule_all le_frozen_aligned_store_read >> strip_tac >>
  irule le_configured_store_replacement >> metis_tac[]
QED

Theorem le_frozen_aligned_load_access:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\
  le_occ_prefix C original s0 oes i os /\ le_occ_prefix C fn s0 es i s /\
  EVERY (le_occ_nonexempt original) oes /\ ~mem_check_exempt original i os /\
  padded_exec_equiv H os s /\ DISJOINT H (set (fn_all_vars original)) /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  set (fn_all_vars original) SUBSET names /\
  (ctx.lctx_addr_space = AddrSp_Memory ==>
    fn = original /\ le_memory_copy_sources original ctx.lctx_bp graph /\
    (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==> dfg_get_def live v = dfg_get_def ctx.lctx_dfg v)) /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\ i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space (normalize_operand live []) i /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME ops /\ ops <> [] ==>
  le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits oes)) key /\
  (!ml a. key = LK_Loc ml /\ eval_operand addr s = SOME a ==>
    le_location_range (le_occ_site ctx.lctx_dfg original oes os)
      ml (w2n a) (addr_space_word_scale ctx.lctx_addr_space))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label original = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `le_configured_context (ctx with lctx_dfg := live)` by fs[le_configured_context_def] >>
  drule_all le_configured_load_opcode >> strip_tac >>
  `le_transfer_generates (ctx with lctx_dfg := live) i key (Var out)` by
    simp[le_transfer_generates_def] >>
  Q.SUBGOAL_THEN `?ob. lookup_block os.vs_current_bb original.fn_blocks = SOME ob /\
    os.vs_inst_idx < LENGTH ob.bb_instructions /\ i = EL os.vs_inst_idx ob.bb_instructions`
    (qx_choose_then `ob` (map_every assume_tac o CONJUNCTS))
  >- (qpat_assum `le_occ_prefix C original s0 oes i os` (mp_tac o MATCH_MP le_occ_prefix_active) >>
      simp[active_inst_def] >> strip_tac >> qexists `bb` >> simp[] >>
      metis_tac[MEM_lookup_block, wf_function_def, venomInstTheory.fn_labels_def]) >>
  `MEM ob original.fn_blocks /\ MEM i ob.bb_instructions /\ ob.bb_label = os.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label, EL_MEM] >>
  `!v. addr = Var v ==> v IN names /\ v NOTIN H` by
    (rpt strip_tac >> `MEM v (fn_all_vars original)` by
       metis_tac[inst_operand_var_in_fn_all_vars, MEM] >>
     fs[SUBSET_DEF, IN_DISJOINT] >> metis_tac[]) >>
  `!v. key = LK_Op (Var v) ==> v IN names /\ v NOTIN H` by suspend "key_names" >>
  Q.SUBGOAL_THEN `?w. eval_operand addr s = SOME w` (qx_choose_then `w` assume_tac)
  >- (mp_tac (Q.INST [`C` |-> `C`, `original` |-> `original`, `fn` |-> `fn`,
        `ctx` |-> `ctx`, `live` |-> `live`, `graph` |-> `graph`, `gen` |-> `Var out`,
        `i` |-> `i`, `oi` |-> `i`, `s0` |-> `s0`, `os0` |-> `s0`,
        `es` |-> `es`, `oes` |-> `oes`, `os` |-> `os`, `s` |-> `s`,
        `ops` |-> `ops`, `key` |-> `key`] le_frozen_present_address_value) >>
      simp[]) >>
  `eval_operand addr os = eval_operand addr s` by
    (match_mp_tac (Q.INST [`V` |-> `H`] le_padded_operand_agreement) >>
     fs[padded_exec_equiv_def] >> metis_tac[]) >>
  `ctx.lctx_config.lc_store <> SOME i.inst_opcode` by
    gvs[le_configured_context_def, memory_config_def, storage_config_def,
        transient_config_def, dload_config_def, calldataload_config_def] >>
  mp_tac (Q.INST [`C` |-> `C`, `original` |-> `original`, `s0` |-> `s0`, `R` |-> `R`,
    `es` |-> `oes`, `i` |-> `i`, `s` |-> `os`, `gen` |-> `Var out`,
    `operands` |-> `ops`, `w` |-> `w`, `key` |-> `key`] le_frozen_visit_key_demand) >>
  impl_tac
  >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]] >>
      strip_tac >> qexistsl [`graph`, `names`, `rename`] >> gvs[] >>
      first_assum ACCEPT_TAC) >>
  metis_tac[optionTheory.SOME_11]
QED

Resume le_frozen_aligned_load_access[key_names]:
  `fn_reachable original ob.bb_label` by metis_tac[le_occ_prefix_reachable] >>
  `os.vs_inst_idx <= LENGTH ob.bb_instructions` by simp[] >>
  gen_tac >> disch_tac >>
  `MEM v (fn_all_vars original)` by
    (irule le_frozen_point_key_var_source >> simp[] >>
     qexistsl [`ob`, `ctx`, `os.vs_inst_idx`, `ops`] >> gvs[]) >>
  fs[SUBSET_DEF, IN_DISJOINT] >> metis_tac[]
QED

Finalise le_frozen_aligned_load_access

Theorem le_frozen_aligned_store_read_at:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original os0 /\ le_sites_ok C original os0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_state fn s0 /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  oi = i /\ EVERY (le_occ_nonexempt original) oes /\ ~mem_check_exempt original oi os /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  (ctx.lctx_addr_space = AddrSp_Memory ==>
    fn = original /\ le_memory_copy_sources original ctx.lctx_bp graph /\
    (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==> dfg_get_def live v = dfg_get_def ctx.lctx_dfg v)) /\
  ctx.lctx_config.lc_store = SOME i.inst_opcode /\ inst_wf i /\
  load_elim_inst (ctx with lctx_dfg := live) selected
    (df_at NONE (load_analyze ctx original) os.vs_current_bb os.vs_inst_idx) i =
    mk_nop_inst i ==>
  ?addr value a w. i.inst_operands = [addr; value] /\ i.inst_outputs = [] /\
    eval_operand addr s = SOME a /\ eval_operand value s = SOME w /\
    le_read_address ctx.lctx_addr_space (w2n a) s = SOME w
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `le_configured_context (ctx with lctx_dfg := live)` by fs[le_configured_context_def] >>
  `(ctx with lctx_dfg := live).lctx_config.lc_store = SOME i.inst_opcode` by simp[] >>
  drule_all (Q.INST [`ctx` |-> `ctx with lctx_dfg := live`] le_configured_store_nop_test) >>
  simp[] >> strip_tac >>
  drule_all le_configured_store_opcode >> strip_tac >>
  drule_all le_configured_store_outputs >> strip_tac >>
  qabbrev_tac `key = load_get_write_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i` >>
  `i.inst_opcode <> PHI /\ MEM addr i.inst_operands /\ MEM value i.inst_operands` by gvs[] >>
  `fn_entry_label original = SOME os0.vs_current_bb /\
    fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME vs` by gvs[Abbr `key`] >>
  `?ob. lookup_block os.vs_current_bb original.fn_blocks = SOME ob /\
    os.vs_inst_idx < LENGTH ob.bb_instructions /\ EL os.vs_inst_idx ob.bb_instructions = oi` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup] >>
  pop_assum strip_assume_tac >>
  `(!v. MEM (Var v) vs ==> v IN names) /\
    (!v. key = LK_Op (Var v) ==> v IN names /\ v NOTIN G) /\
    (!v. MEM (Var v) i.inst_operands ==> v IN names /\ v NOTIN G)` by suspend "variables" >>
  `le_transfer_generates (ctx with lctx_dfg := live) i key value` by
    (simp[le_transfer_generates_def, Abbr `key`] >>
     gvs[le_configured_context_def, memory_config_def, storage_config_def, transient_config_def,
       dload_config_def, calldataload_config_def]) >>
  `?a. eval_operand addr s = SOME a` by
    (mp_tac (Q.INST [`H` |-> `G`, `gen` |-> `value`, `ops` |-> `vs`] le_frozen_present_address_value) >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[HD]]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `eval_operand addr os = SOME a /\ eval_operand value os = eval_operand value s` by
    (conj_tac
     >- (`eval_operand addr os = eval_operand addr s` by
          (match_mp_tac (Q.INST [`V` |-> `G`] le_padded_operand_agreement) >>
           fs[padded_exec_equiv_def] >> metis_tac[]) >> simp[]) >>
     match_mp_tac (Q.INST [`V` |-> `G`] le_padded_operand_agreement) >>
     fs[padded_exec_equiv_def] >> metis_tac[]) >>
  `!w. eval_operand value s = SOME w ==>
    (?fuel trace. trace = frame_visits [] (trace_function fuel C original os0) /\
      LENGTH (le_occ_visits oes) < LENGTH trace /\
      le_key_demanded ctx trace (LENGTH (le_occ_visits oes)) key /\
      (!j. j < LENGTH (le_occ_visits oes) ==> ~visit_exempt (EL j trace))) /\
    (!ml. key = LK_Loc ml ==> le_location_range (le_occ_site ctx.lctx_dfg original oes os)
       ml (w2n a) (addr_space_word_scale ctx.lctx_addr_space))` by suspend "demand" >>
  `?w. le_key_read_at (le_occ_site ctx.lctx_dfg original oes os)
         ctx.lctx_addr_space key s = SOME w /\ eval_operand value s = SOME w` by
    (mp_tac (Q.INST [`R` |-> `R`, `oi` |-> `oi`, `original` |-> `original`, `fn` |-> `fn`,
        `names` |-> `names`, `key` |-> `key`, `value` |-> `value`, `vs` |-> `vs`]
      le_frozen_aligned_store_test_value_at) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
       >- metis_tac[]
       >- (fs[EVERY_MEM] >> qx_gen_tac `item` >> disch_tac >>
           qpat_assum `!x. MEM x vs ==> _` (qspec_then `item` mp_tac) >>
           Cases_on `item` >> Cases_on `value` >> simp[])
       >- metis_tac[]) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `le_key_address_at (le_occ_site ctx.lctx_dfg original oes os) ctx.lctx_addr_space key s =
    SOME (w2n a)` by
    (match_mp_tac (Q.INST [`ctx` |-> `ctx`, `fn` |-> `fn`, `i` |-> `i`, `s0` |-> `s0`,
        `es` |-> `es`, `gen` |-> `value`, `names` |-> `names`, `live` |-> `live`, `graph` |-> `graph`]
       le_frozen_generated_key_address_at) >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[HD]]) >>
  qexistsl [`addr`, `value`, `a`, `w`] >> fs[le_key_read_at_def]
QED

Resume le_frozen_aligned_store_read_at[variables]:
  `MEM ob original.fn_blocks /\ ob.bb_label = os.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `fn_reachable original ob.bb_label` by metis_tac[le_occ_prefix_reachable] >>
  `os.vs_inst_idx <= LENGTH ob.bb_instructions` by simp[] >>
  `MEM i ob.bb_instructions` by metis_tac[EL_MEM] >>
  rpt conj_tac >> rpt gen_tac >> disch_tac
  >- (`MEM v (fn_all_vars original)` by metis_tac[le_analyze_point_var_source] >>
      fs[SUBSET_DEF] >> metis_tac[])
  >- (`MEM v (fn_all_vars original)` by
        (irule le_frozen_point_key_var_source >> simp[] >>
         qexistsl [`ob`, `ctx`, `os.vs_inst_idx`, `vs`] >> gvs[]) >>
      fs[SUBSET_DEF, IN_DISJOINT] >> metis_tac[]) >>
  `MEM v (fn_all_vars original)` by metis_tac[inst_operand_var_in_fn_all_vars] >>
  fs[SUBSET_DEF, IN_DISJOINT] >> metis_tac[]
QED

Resume le_frozen_aligned_store_read_at[demand]:
  gen_tac >> disch_tac >>
  mp_tac (Q.INST [`C` |-> `C`, `original` |-> `original`, `s0` |-> `os0`, `R` |-> `R`,
    `es` |-> `oes`, `i` |-> `oi`, `s` |-> `os`, `gen` |-> `value`,
    `operands` |-> `vs`, `w` |-> `a`] le_frozen_visit_key_demand) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[HD]]) >>
  simp[]
QED

Finalise le_frozen_aligned_store_read_at

Theorem le_frozen_aligned_source_store_at:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original os0 /\ le_sites_ok C original os0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_state fn s0 /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  oi = i /\ EVERY (le_occ_nonexempt original) oes /\ ~mem_check_exempt original oi os /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  (ctx.lctx_addr_space = AddrSp_Memory ==>
    fn = original /\ le_memory_copy_sources original ctx.lctx_bp graph /\
    (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==> dfg_get_def live v = dfg_get_def ctx.lctx_dfg v)) /\
  ctx.lctx_config.lc_store = SOME i.inst_opcode /\ inst_wf i /\
  ~s.vs_call_ctx.cc_static /\
  load_elim_inst (ctx with lctx_dfg := live) selected
    (df_at NONE (load_analyze ctx original) os.vs_current_bb os.vs_inst_idx) i =
    mk_nop_inst i ==>
  ?s'. step_inst k C i s = OK s' /\ padded_exec_equiv H s' s /\
       s'.vs_current_bb = s.vs_current_bb /\
       s'.vs_prev_bb = s.vs_prev_bb /\ s'.vs_inst_idx = s.vs_inst_idx
Proof
  strip_tac >>
  drule_all (Q.INST [`R` |-> `R`] le_frozen_aligned_store_read_at) >> strip_tac >>
  `?s'. step_inst k C i s = OK s'` by
    (gvs[le_configured_context_def, memory_config_def, storage_config_def,
         transient_config_def, dload_config_def, calldataload_config_def] >>
     simp[Once step_inst_def, step_inst_base_opcode_eqs, exec_write2_def,
          eval_operands_def]) >>
  pop_assum strip_assume_tac >> qexists_tac `s'` >> simp[] >>
  irule le_configured_redundant_store_state >> metis_tac[]
QED

Theorem le_frozen_aligned_source_store:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  ctx.lctx_config.lc_store = SOME i.inst_opcode /\ inst_wf i /\
  ~s.vs_call_ctx.cc_static /\
  load_elim_inst (ctx with lctx_dfg := live) selected
    (df_at NONE (load_analyze ctx original) os.vs_current_bb os.vs_inst_idx) i =
    mk_nop_inst i ==>
  ?s'. step_inst k C i s = OK s' /\ padded_exec_equiv H s' s /\
       s'.vs_current_bb = s.vs_current_bb /\
       s'.vs_prev_bb = s.vs_prev_bb /\ s'.vs_inst_idx = s.vs_inst_idx
Proof
  strip_tac >>
  drule_all le_frozen_aligned_store_read >> strip_tac >>
  `?s'. step_inst k C i s = OK s'` by
    (gvs[le_configured_context_def, memory_config_def, storage_config_def,
         transient_config_def, dload_config_def, calldataload_config_def] >>
     simp[Once step_inst_def, step_inst_base_opcode_eqs, exec_write2_def,
          eval_operands_def]) >>
  pop_assum strip_assume_tac >> qexists_tac `s'` >> simp[] >>
  irule le_configured_redundant_store_state >> metis_tac[]
QED

Theorem le_frozen_predecessor_phi_operand:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ cfg_analyze fn = cfg_analyze original /\
  fn_labels fn = fn_labels original /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  (!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
    ?pb'. MEM pb' fn.fn_blocks /\ pb'.bb_label = pb.bb_label /\
          def_available_at fn pb' NONE v) /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\ pre <> [] /\
  le_configured_context ctx /\
  compute_phi_action visit_supply m (cfg_analyze original) (load_analyze ctx original)
    key lbl inst = SOME (pa,visit_supply') /\
  bb.bb_label = pa.pa_join_lbl ==>
  ?pred pairs v w.
    u.vs_prev_bb = SOME pred /\
    MEM pred (cfg_preds_of (cfg_analyze original) pa.pa_join_lbl) /\
    pa.pa_phi_ops = mk_phi_ops_from_pairs pairs /\
    MAP FST pairs = cfg_preds_of (cfg_analyze original) pa.pa_join_lbl /\
    MEM (pred,v) pairs /\
    FLOOKUP (unwrap_load_lattice
      (df_boundary NONE (load_analyze ctx original) pred)) key = SOME [Var v] /\
    lookup_var v u = SOME w
Proof
  strip_tac >>
  `compute_phi_action visit_supply m (cfg_analyze fn) (load_analyze ctx original)
    key lbl inst = SOME (pa,visit_supply')` by metis_tac[] >>
  drule_all le_occ_prefix_phi_selected >> strip_tac >>
  `MEM prev fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `?pb. lookup_block prev.bb_label original.fn_blocks = SOME pb` by
    metis_tac[le_round_current_label_lookup] >>
  `MEM pb original.fn_blocks /\ pb.bb_label = prev.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `def_available_at original pb NONE v` by
    (irule le_static_boundary_singleton_available >> simp[] >> metis_tac[]) >>
  `def_available_at fn prev NONE v` by
    (first_x_assum drule_all >> strip_tac >>
     `lookup_block pb'.bb_label fn.fn_blocks = SOME pb'` by
       (irule MEM_lookup_block >> fs[wf_function_def, venomInstTheory.fn_labels_def]) >>
     `prev.bb_label = t.vs_current_bb` by metis_tac[lookup_block_label] >>
     metis_tac[optionTheory.SOME_11]) >>
  drule_all le_occ_prefix_boundary_operand_defined >> strip_tac >>
  qexistsl [`prev.bb_label`, `pairs`, `v`, `w`] >> simp[] >> metis_tac[]
QED

Theorem le_frozen_predecessor_phi_value:
  wf_function fn /\ fn_inst_wf fn /\ cfg_analyze fn = cfg_analyze original /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\ pre <> [] /\
  le_frozen_lattice_sound C original fn sites demanded space result s0 /\
  compute_phi_action visit_supply m (cfg_analyze original) result key lbl inst =
    SOME (pa,visit_supply') /\
  bb.bb_label = pa.pa_join_lbl /\ demanded pre u key ==>
  ?pred pairs v w.
    u.vs_prev_bb = SOME pred /\
    MEM pred (cfg_preds_of (cfg_analyze original) pa.pa_join_lbl) /\
    pa.pa_phi_ops = mk_phi_ops_from_pairs pairs /\
    MAP FST pairs = cfg_preds_of (cfg_analyze original) pa.pa_join_lbl /\
    MEM (pred,v) pairs /\
    FLOOKUP (unwrap_load_lattice (df_boundary NONE result pred)) key = SOME [Var v] /\
    lookup_var v u = SOME w /\ le_key_read_at (sites pre u) space key u = SOME w
Proof
  strip_tac >>
  drule_all le_occ_prefix_phi_predecessor >> strip_tac >>
  `MEM prev.bb_label (cfg_preds_of (cfg_analyze original) pa.pa_join_lbl)` by metis_tac[] >>
  drule_all le_compute_phi_action_selected >> strip_tac >>
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _ _` mp_tac >>
  simp[le_frozen_lattice_sound_def] >> strip_tac >>
  `?w. le_key_read_at (sites pre u) space key u = SOME w /\ eval_operand (Var v) u = SOME w` by
    (qpat_x_assum `!i s pre bb u p suffix pred key op. _ ==> _`
      (qspecl_then [`i`, `s`, `pre`, `bb`, `u`, `p`, `suffix`, `prev.bb_label`,
        `key`, `Var v`] mp_tac) >> simp[]) >>
  qexistsl [`pairs`, `w`] >> gvs[eval_operand_def]
QED

Theorem le_frozen_singleton_visit_sound:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label original = fn_entry_label fn /\ fn_cfg_edge original = fn_cfg_edge fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  MEM bb fn.fn_blocks /\ lookup_block bb.bb_label original.fn_blocks = SOME orig /\
  n < LENGTH orig.bb_instructions /\ k < LENGTH bb.bb_instructions /\
  k = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  i = EL k bb.bb_instructions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space (load_analyze ctx original) s0 /\
  le_occ_prefix C fn s0 es j s /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
  i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original) bb.bb_label n))
    key = SOME [op] ==>
  le_copy_graph_sound (dfg_add_defs graph [out] (mk_assign_inst i op)) es
Proof
  strip_tac >>
  `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  match_mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`,
    `j` |-> `j`, `s` |-> `s`, `s0` |-> `s0`] le_copy_graph_sound_add) >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
  qx_genl_tac [`b`, `idx`, `fuel`, `u`, `t`] >> strip_tac >>
  `le_occ_valid C fn (StepOcc b idx fuel u t)` by metis_tac[le_occ_prefix_member] >>
  fs[le_occ_valid_def] >>
  `b = bb` by
    (irule wf_function_instruction_block >> metis_tac[lookup_block_MEM, EL_MEM]) >>
  `idx = k` by
    (gvs[] >> metis_tac[mem2varBlockSimHelpersTheory.wf_bb_EL_inj, wf_function_def]) >>
  qpat_x_assum `b = bb` SUBST_ALL_TAC >>
  qpat_x_assum `idx = k` SUBST_ALL_TAC >>
  `?pre. le_occ_prefix C fn s0 pre i u /\ (!e. MEM e pre ==> MEM e es)` by
    metis_tac[loadElimSingletonAvailabilityTheory.le_occ_prefix_step_before] >>
  pop_assum strip_assume_tac >>
  `le_copy_graph_sound graph pre` by metis_tac[le_copy_graph_sound_subset] >>
  `u.vs_current_bb = bb.bb_label` by metis_tac[lookup_block_label] >>
  `!v. addr = Var v ==> v IN names` by
    (fs[SUBSET_DEF] >> metis_tac[inst_operand_var_in_fn_all_vars, MEM]) >>
  `!v. key = LK_Op (Var v) ==> v IN names` by suspend "key" >>
  `?w. le_key_read ctx.lctx_addr_space key u = SOME w /\ eval_operand op u = SOME w` by
    suspend "singleton" >>
  pop_assum strip_assume_tac >>
  `step_inst fuel C i u = OK t` by metis_tac[] >>
  drule_all le_frozen_visit_load_value >> strip_tac >>
  gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Resume le_frozen_singleton_visit_sound[key]:
  rpt strip_tac >>
  `fn_reachable fn bb.bb_label` by metis_tac[le_occ_prefix_reachable] >>
  `fn_reachable original orig.bb_label` by
    (`orig.bb_label = bb.bb_label` by metis_tac[lookup_block_label] >>
     gvs[fn_reachable_def]) >>
  `MEM orig original.fn_blocks /\ orig.bb_label = bb.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM v (fn_all_vars original)` by
    (irule le_frozen_point_key_var_source >> simp[] >>
     qexistsl [`orig`, `ctx`, `n`, `[op]`] >>
     simp[] >> metis_tac[]) >>
  fs[SUBSET_DEF]
QED

Resume le_frozen_singleton_visit_sound[singleton]:
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT1 o REWRITE_RULE [le_frozen_lattice_sound_def]) >>
  disch_then (qspecl_then [`pre`, `i`, `u`, `bb`, `orig`, `n`, `key`, `op`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- (qpat_assum `u.vs_current_bb = bb.bb_label`
            (fn th => pure_rewrite_tac [th]) >> first_assum ACCEPT_TAC)
      >- metis_tac[] >>
      qpat_assum `u.vs_current_bb = bb.bb_label`
        (fn th => pure_rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  pure_rewrite_tac [le_key_read_at_allocas] >> disch_then ACCEPT_TAC
QED
Finalise le_frozen_singleton_visit_sound

Theorem le_frozen_singleton_visit_sound_at:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label original = fn_entry_label fn /\ fn_cfg_edge original = fn_cfg_edge fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  MEM bb fn.fn_blocks /\ lookup_block bb.bb_label original.fn_blocks = SOME orig /\
  n < LENGTH orig.bb_instructions /\ k < LENGTH bb.bb_instructions /\
  k = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  i = EL k bb.bb_instructions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  le_frozen_lattice_sound C original fn sites demanded
    ctx.lctx_addr_space (load_analyze ctx original) s0 /\
  (!pre fuel u t suffix.
    es = pre ++ StepOcc bb k fuel u t :: suffix /\
    le_occ_prefix C fn s0 pre i u /\ step_inst fuel C i u = OK t ==>
    demanded pre u key /\
    (!ml w. key = LK_Loc ml /\ eval_operand addr u = SOME w ==>
      le_location_range (sites pre u) ml (w2n w) (addr_space_word_scale ctx.lctx_addr_space))) /\
  le_occ_prefix C fn s0 es j s /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
  i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original) bb.bb_label n))
    key = SOME [op] ==>
  le_copy_graph_sound (dfg_add_defs graph [out] (mk_assign_inst i op)) es
Proof
  strip_tac >>
  `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  match_mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`,
    `j` |-> `j`, `s` |-> `s`, `s0` |-> `s0`] le_copy_graph_sound_add) >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
  qx_genl_tac [`b`, `idx`, `fuel`, `u`, `t`] >> strip_tac >>
  `le_occ_valid C fn (StepOcc b idx fuel u t)` by metis_tac[le_occ_prefix_member] >>
  fs[le_occ_valid_def] >>
  `b = bb` by
    (irule wf_function_instruction_block >> metis_tac[lookup_block_MEM, EL_MEM]) >>
  `idx = k` by
    (gvs[] >> metis_tac[mem2varBlockSimHelpersTheory.wf_bb_EL_inj, wf_function_def]) >>
  qpat_x_assum `b = bb` SUBST_ALL_TAC >>
  qpat_x_assum `idx = k` SUBST_ALL_TAC >>
  drule (iffLR MEM_SPLIT) >> disch_then (qx_choosel_then [`pre`, `suffix`] assume_tac) >>
  `le_occ_prefix C fn s0 pre i u` by metis_tac[le_occ_prefix_step_split] >>
  `le_copy_graph_sound graph pre` by
    (irule le_copy_graph_sound_subset >> qexists `es` >> simp[]) >>
  `step_inst fuel C i u = OK t` by metis_tac[] >>
  qpat_assum `!pre fuel u t suffix. _ ==> _`
    (qspecl_then [`pre`, `fuel`, `u`, `t`, `suffix`] mp_tac) >>
  impl_tac
  >- (conj_tac
      >- (qpat_assum `k = u.vs_inst_idx` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
          PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> first_assum ACCEPT_TAC) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `u.vs_current_bb = bb.bb_label` by metis_tac[lookup_block_label] >>
  `!v. addr = Var v ==> v IN names` by
    (fs[SUBSET_DEF] >> metis_tac[inst_operand_var_in_fn_all_vars, MEM]) >>
  `!v. key = LK_Op (Var v) ==> v IN names` by suspend "key" >>
  `?w. le_key_read_at (sites pre u) ctx.lctx_addr_space key u = SOME w /\
       eval_operand op u = SOME w` by suspend "singleton" >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`site` |-> `sites (pre : le_occurrence list) (u : venom_state)`, `es` |-> `pre`, `s` |-> `u`,
    `out` |-> `out`, `key` |-> `key`, `rename` |-> `rename`, `names` |-> `names`]
    le_frozen_visit_load_value_at) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  strip_tac >> gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Resume le_frozen_singleton_visit_sound_at[key]:
  rpt strip_tac >>
  `fn_reachable fn bb.bb_label` by metis_tac[le_occ_prefix_reachable] >>
  `fn_reachable original orig.bb_label` by
    (`orig.bb_label = bb.bb_label` by metis_tac[lookup_block_label] >>
     gvs[fn_reachable_def]) >>
  `MEM orig original.fn_blocks /\ orig.bb_label = bb.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM v (fn_all_vars original)` by
    (irule le_frozen_point_key_var_source >> simp[] >>
     qexistsl [`orig`, `ctx`, `n`, `[op]`] >>
     simp[] >> metis_tac[]) >>
  fs[SUBSET_DEF]
QED

Resume le_frozen_singleton_visit_sound_at[singleton]:
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT1 o REWRITE_RULE [le_frozen_lattice_sound_def]) >>
  disch_then (qspecl_then [`pre`, `i`, `u`, `bb`, `orig`, `n`, `key`, `op`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- (qpat_assum `u.vs_current_bb = bb.bb_label`
            (fn th => pure_rewrite_tac [th]) >> first_assum ACCEPT_TAC)
      >- metis_tac[]
      >- (qpat_assum `u.vs_current_bb = bb.bb_label`
            (fn th => pure_rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
      metis_tac[]) >>
  disch_then ACCEPT_TAC
QED
Finalise le_frozen_singleton_visit_sound_at

Triviality le_load_copy_graph_dfg[simp]:
  le_load_copy_graph (ctx with lctx_dfg := d) fn graph <=>
  le_load_copy_graph ctx fn graph
Proof
  simp[le_load_copy_graph_def]
QED

Theorem le_frozen_collected_graphs_with:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label original = fn_entry_label fn /\ fn_cfg_edge original = fn_cfg_edge fn /\
  fn_labels fn = fn_labels original /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  (!bb orig. MEM bb fn.fn_blocks /\
    lookup_block bb.bb_label original.fn_blocks = SOME orig ==>
    LENGTH orig.bb_instructions <= LENGTH bb.bb_instructions /\
    !n v. n < LENGTH orig.bb_instructions /\
      def_available_at original orig (SOME (EL n orig.bb_instructions)) v ==>
      def_available_at fn bb (SOME (EL (LENGTH bb.bb_instructions -
        LENGTH orig.bb_instructions + n) bb.bb_instructions)) v) /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!i v. MEM i (fn_insts fn) /\ i.inst_opcode = ctx.lctx_config.lc_load /\
    i.inst_outputs = [v] ==> bp_get_ptrs ctx.lctx_bp v = []) /\
  names = set (fn_all_vars original) UNION set (fn_all_vars fn) /\
  le_round_name_bound original fn su /\
  (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==> v IN names) /\
  P (dfg_build_function fn) /\
  (!bb orig n k inst v addr op live graph rename.
    MEM bb fn.fn_blocks /\ lookup_block bb.bb_label original.fn_blocks = SOME orig /\
    n < LENGTH orig.bb_instructions /\ k < LENGTH bb.bb_instructions /\
    k = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
    inst = EL k bb.bb_instructions /\
    le_load_copy_graph ctx fn graph /\ P graph /\
    le_phi_sink_graph graph live names rename /\
    (!x. bp_get_ptrs ctx.lctx_bp x <> [] ==>
      dfg_get_def live x = dfg_get_def (dfg_build_function fn) x) /\
    inst.inst_opcode = ctx.lctx_config.lc_load /\ inst.inst_operands = [addr] /\
    inst.inst_outputs = [v] /\
    FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original) bb.bb_label n))
      (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
        (normalize_operand live []) inst) = SOME [op] ==>
    P (dfg_add_defs graph [v] (mk_assign_inst inst op))) /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  collect_phi_actions su m visit (cfg_analyze original) (load_analyze ctx original)
    original fn = (actions,su',blocks) ==>
  LIST_REL (\bb b. ?orig tail.
    lookup_block bb.bb_label original.fn_blocks = SOME orig /\
    b.bb_label = bb.bb_label /\
    b.bb_instructions = TAKE (LENGTH bb.bb_instructions - LENGTH orig.bb_instructions)
      bb.bb_instructions ++ tail /\
    LIST_REL (\(n,inst) out. ?live selected graph rename.
      le_load_copy_graph ctx fn graph /\ P graph /\
      le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
      (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==>
        dfg_get_def live v = dfg_get_def (dfg_build_function fn) v) /\
      set selected SUBSET set actions /\
      (!pa. MEM pa selected ==>
        ?recv recv'. compute_phi_action recv m (cfg_analyze original) (load_analyze ctx original)
          (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
            (normalize_operand live []) inst) bb.bb_label inst = SOME (pa,recv')) /\
      out = load_elim_inst (ctx with lctx_dfg := live) selected
        (df_at NONE (load_analyze ctx original) bb.bb_label n) inst)
      (MAPi (\n inst. (n,inst))
        (DROP (LENGTH bb.bb_instructions - LENGTH orig.bb_instructions)
          bb.bb_instructions)) tail) fn.fn_blocks blocks
Proof
strip_tac >>
  qabbrev_tac `valid = \live graph rename.
    le_load_copy_graph ctx fn graph /\ P graph /\
    le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
    (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==>
      dfg_get_def live v = dfg_get_def (dfg_build_function fn) v)` >>
  qabbrev_tac `pending = \rest supply live.
    ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) rest)) /\
    names SUBSET set supply.irs_used_vars /\
    ?graph rename. valid live graph rename /\
      (!v. v IN names /\ rename v <> v ==> MEM (rename v) supply.irs_used_vars) /\
      (!j v. MEM j rest /\ MEM v j.inst_outputs ==>
        rename v = v /\ FLOOKUP graph.dfg_defs v =
          FLOOKUP (dfg_build_function fn).dfg_defs v)` >>
  `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  `set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names` by simp[] >>
  `ctx.lctx_config.lc_load <> ASSIGN /\ ctx.lctx_config.lc_load <> INVOKE` by
    gvs[le_configured_context_def, memory_config_def, storage_config_def,
        transient_config_def, dload_config_def, calldataload_config_def] >>
  mp_tac (Q.INST [`ctx` |-> `visit`, `cfg` |-> `cfg_analyze original`,
    `result` |-> `load_analyze ctx original`, `P` |-> `pending`,
    `Q` |-> `\bb:basic_block item:num # instruction live.
      ?graph:dfg_analysis. ?rename:string -> string. valid live graph rename`]
    le_collected_block_bodies_invariant) >>
  simp[] >> impl_tac
  >- (conj_tac >- suspend "visit" >> suspend "initial") >>
  strip_tac >>
  qpat_x_assum `LIST_REL _ _ _` (strip_assume_tac o ONCE_REWRITE_RULE [LIST_REL_EL_EQN]) >>
  ONCE_REWRITE_TAC [LIST_REL_EL_EQN] >> conj_tac >- first_assum ACCEPT_TAC >>
  qx_gen_tac `idx` >> strip_tac >>
  qabbrev_tac `bb = EL idx fn.fn_blocks` >>
  `MEM bb fn.fn_blocks` by simp[Abbr `bb`, EL_MEM] >>
  `?orig. lookup_block bb.bb_label original.fn_blocks = SOME orig` by
    metis_tac[le_round_current_label_lookup] >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `!n. n < LENGTH fn.fn_blocks ==> _` (qspec_then `idx` mp_tac) >>
  simp[Abbr `bb`] >> strip_tac >>
  qexists `tail` >> simp[] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  qx_genl_tac [`item`, `out`] >> PairCases_on `item` >>
  simp[Abbr `valid`] >> rpt strip_tac >> metis_tac[]
QED

Resume le_frozen_collected_graphs_with[visit]:
  qx_genl_tac [`bb`, `item`, `rest`, `acts`, `supply`, `live`, `insts`,
    `acts2`, `supply2`, `live2`, `insts2`] >>
  PairCases_on `item` >> simp[] >> strip_tac >>
  rename1 `load_elim_visit_inst _ _ _ _ _ _ (n,j) = _` >>
  `?orig. lookup_block bb.bb_label original.fn_blocks = SOME orig` by
    metis_tac[le_round_current_label_lookup] >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `k = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n` >>
  `LENGTH orig.bb_instructions <= LENGTH bb.bb_instructions` by metis_tac[] >>
  `n < LENGTH orig.bb_instructions /\ k < LENGTH bb.bb_instructions /\
   j = EL k bb.bb_instructions` by
    (qpat_x_assum `MEM (n,j) (MAPi _ _)` mp_tac >>
     simp[MEM_MAPi, LENGTH_DROP, EL_DROP, Abbr `k`] >> decide_tac) >>
  `MEM j bb.bb_instructions /\ MEM j (fn_insts fn)` by
    metis_tac[EL_MEM, MEM_fn_insts] >>
  qpat_x_assum `pending _ _ _` mp_tac >>
  simp[Abbr `pending`, Abbr `valid`, ALL_DISTINCT_APPEND] >> strip_tac >>
  `(!v. MEM v j.inst_outputs ==> v IN names /\ rename v = v /\
     FLOOKUP graph.dfg_defs v = SOME j /\
     FLOOKUP (dfg_build_function fn).dfg_defs v = SOME j)` by
    (rpt strip_tac >>
     `MEM v (fn_all_vars fn)` by metis_tac[inst_output_in_fn_all_vars] >>
     drule_all le_ssa_output_def >> fs[dfg_get_def_def] >> metis_tac[]) >>
  qabbrev_tac `key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) j` >>
  `(!w. FLOOKUP (unwrap_load_lattice
      (df_at NONE (load_analyze ctx original) bb.bb_label n)) key = SOME [Var w] ==>
    w IN names /\ (fn_reachable fn bb.bb_label ==>
      def_available_at fn bb (SOME j) w))` by suspend "available" >>
  mp_tac (le_visit_copy_graph |>

    Q.INST [`ctx` |-> `visit`, `cfg` |-> `cfg_analyze original`,
      `result` |-> `load_analyze ctx original`, `lbl` |-> `bb.bb_label`,
      `i` |-> `j`, `actions` |-> `acts`, `actions'` |-> `acts2`,
      `su` |-> `supply`, `su'` |-> `supply2`, `live'` |-> `live2`,
      `insts'` |-> `insts2`]) >>
  simp[Abbr `key`] >> impl_tac >- suspend "extend" >>
  strip_tac >>
  `!v. bp_get_ptrs ctx.lctx_bp v <> [] ==>
    dfg_get_def live2 v = dfg_get_def (dfg_build_function fn) v` by suspend "tracked" >>
  `!inst v. MEM inst rest /\ MEM v inst.inst_outputs ==>
    rename' v = v /\ FLOOKUP graph'.dfg_defs v =
      FLOOKUP (dfg_build_function fn).dfg_defs v` by
    (rpt gen_tac >> strip_tac >>
     `MEM v (FLAT (MAP (\x. x.inst_outputs) rest))` by
       (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
     `~MEM v j.inst_outputs` by metis_tac[] >>
     metis_tac[]) >>
  simp[] >> conj_tac
  >- (qexistsl [`graph'`, `rename'`] >> simp[] >> metis_tac[]) >>
  qexistsl [`graph`, `rename`] >> simp[]
QED

Resume le_frozen_collected_graphs_with[available]:
  rpt gen_tac >> strip_tac >>
  `MEM orig original.fn_blocks /\ orig.bb_label = bb.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM w (fn_all_vars original)` by
    (irule le_analyze_point_var_source >> simp[] >>
     qexistsl [`orig`, `ctx`, `key`, `bb.bb_label`, `n`, `[Var w]`] >> simp[]) >>
  conj_tac >- (fs[SUBSET_DEF] >> metis_tac[]) >>
  strip_tac >>
  `fn_reachable original orig.bb_label` by gvs[fn_reachable_def] >>
  `def_available_at original orig (SOME (EL n orig.bb_instructions)) w` by
    (irule le_static_singleton_point_available >> simp[] >>
     qexistsl [`ctx`, `key`] >> simp[]) >>
  metis_tac[]
QED

Resume le_frozen_collected_graphs_with[extend]:
  qpat_x_assum `visit = _` SUBST_ALL_TAC >> simp[] >> rpt conj_tac
  >- metis_tac[]
  >- (qx_genl_tac [`v`, `addr`, `op`] >> strip_tac >>
      qpat_assum `!bb orig n k inst v addr op live graph rename. _ ==> _`
        (qspecl_then [`bb`, `orig`, `n`, `k`, `j`, `v`, `addr`, `op`,
          `live`, `graph`, `rename`] mp_tac) >>
      simp[]) >>
  metis_tac[]
QED

Resume le_frozen_collected_graphs_with[tracked]:
  qpat_x_assum `visit = _` SUBST_ALL_TAC >>
  qpat_x_assum `names = _` SUBST_ALL_TAC >>
  `!v. bp_get_ptrs ctx.lctx_bp v <> [] ==> MEM v supply.irs_used_vars` by
    (fs[SUBSET_DEF] >> metis_tac[]) >>
  `!v. (EL k bb.bb_instructions).inst_opcode = ctx.lctx_config.lc_load /\
       (EL k bb.bb_instructions).inst_outputs = [v] ==>
       bp_get_ptrs ctx.lctx_bp v = []` by metis_tac[] >>
  mp_tac (Q.INST [`ctx` |-> `ctx with lctx_dfg := dfg_build_function fn`,
    `i` |-> `EL k bb.bb_instructions`, `su` |-> `supply`, `su'` |-> `supply2`,
    `live` |-> `live`, `live'` |-> `live2`, `actions` |-> `acts`, `actions'` |-> `acts2`,
    `insts` |-> `insts`, `insts'` |-> `insts2`, `n` |-> `n`, `lbl` |-> `bb.bb_label`,
    `cfg` |-> `cfg_analyze original`, `result` |-> `load_analyze ctx original`, `m` |-> `m`]
    le_visit_preserves_tracked_defs) >>
  simp[] >> metis_tac[]
QED

Resume le_frozen_collected_graphs_with[initial]:
  simp[Abbr `pending`, Abbr `valid`] >>
  conj_tac >-
    (qpat_assum `ssa_form fn` (mp_tac o MATCH_MP le_visited_outputs_distinct) >> simp[]) >>
  conj_tac >- fs[le_round_name_bound_def, UNION_SUBSET] >>
  qexistsl [`dfg_build_function fn`, `\v. v`] >>
  simp[le_load_copy_graph_def, INJ_DEF, le_phi_sink_graph_build]
QED
Finalise le_frozen_collected_graphs_with

Theorem le_frozen_collected_graphs:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label original = fn_entry_label fn /\ fn_cfg_edge original = fn_cfg_edge fn /\
  fn_labels fn = fn_labels original /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  (!bb orig. MEM bb fn.fn_blocks /\
    lookup_block bb.bb_label original.fn_blocks = SOME orig ==>
    LENGTH orig.bb_instructions <= LENGTH bb.bb_instructions /\
    !n v. n < LENGTH orig.bb_instructions /\
      def_available_at original orig (SOME (EL n orig.bb_instructions)) v ==>
      def_available_at fn bb (SOME (EL (LENGTH bb.bb_instructions -
        LENGTH orig.bb_instructions + n) bb.bb_instructions)) v) /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space (load_analyze ctx original) s0 /\
  le_occ_prefix C fn s0 es i s /\
  names = set (fn_all_vars original) UNION set (fn_all_vars fn) /\
  le_round_name_bound original fn su /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  collect_phi_actions su m visit (cfg_analyze original) (load_analyze ctx original)
    original fn = (actions,su',blocks) ==>
  LIST_REL (\bb b. ?orig tail.
    lookup_block bb.bb_label original.fn_blocks = SOME orig /\
    b.bb_label = bb.bb_label /\
    b.bb_instructions = TAKE (LENGTH bb.bb_instructions - LENGTH orig.bb_instructions)
      bb.bb_instructions ++ tail /\
    LIST_REL (\(n,inst) out. ?live selected graph rename.
      le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
      le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
      set selected SUBSET set actions /\
      (!pa. MEM pa selected ==>
        ?recv recv'. compute_phi_action recv m (cfg_analyze original) (load_analyze ctx original)
          (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
            (normalize_operand live []) inst) bb.bb_label inst = SOME (pa,recv')) /\
      out = load_elim_inst (ctx with lctx_dfg := live) selected
        (df_at NONE (load_analyze ctx original) bb.bb_label n) inst)
      (MAPi (\n inst. (n,inst))
        (DROP (LENGTH bb.bb_instructions - LENGTH orig.bb_instructions)
          bb.bb_instructions)) tail) fn.fn_blocks blocks
Proof
  strip_tac >>
  `le_copy_graph_sound (dfg_build_function fn) es` by metis_tac[le_copy_graph_sound_build] >>
  mp_tac (Q.INST [`P` |-> `\graph. le_copy_graph_sound graph es`,
    `ctx` |-> `ctx`, `original` |-> `original`,
    `fn` |-> `fn`,
    `m` |-> `m`, `su` |-> `su`, `su'` |-> `su'`, `visit` |-> `visit`,
    `actions` |-> `actions`, `blocks` |-> `blocks`, `names` |-> `names`]
    le_frozen_collected_graphs_with) >>
  simp[le_copy_graph_sound_build] >> impl_tac
  >- (rpt gen_tac >> strip_tac >>
      qabbrev_tac `k = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n` >>
      mp_tac (Q.INST [`C` |-> `C`, `addr` |-> `addr`, `ctx` |-> `ctx`,
        `bb` |-> `bb`, `fn` |-> `fn`, `j` |-> `i`, `k` |-> `k`,
        `i` |-> `EL k bb.bb_instructions`, `out` |-> `v`, `n` |-> `n`, `op` |-> `op`,
        `key` |-> `load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
                    (normalize_operand live []) (EL k bb.bb_instructions)`,
        `live` |-> `live`, `graph` |-> `graph`, `es` |-> `es`, `names` |-> `names`,
        `orig` |-> `orig`, `original` |-> `original`, `rename` |-> `rename`,
        `s` |-> `s`, `s0` |-> `s0`] le_frozen_singleton_visit_sound) >>
      simp[Abbr `k`]) >>
  simp[]
QED

Theorem le_frozen_visit_at_with:
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  result = load_analyze ctx original /\
  collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  LIST_REL (\bb b. ?orig tail.
    lookup_block bb.bb_label original.fn_blocks = SOME orig /\
    b.bb_label = bb.bb_label /\
    b.bb_instructions = TAKE (LENGTH bb.bb_instructions - LENGTH orig.bb_instructions)
      bb.bb_instructions ++ tail /\
    LIST_REL (\(n,inst) out. ?live selected graph rename.
      le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
      le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
      P live graph /\
      set selected SUBSET set actions /\
      (!pa. MEM pa selected ==>
        ?recv recv'. compute_phi_action recv (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) (cfg_analyze original) result
          (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
            (normalize_operand live []) inst) bb.bb_label inst = SOME (pa,recv')) /\
      out = load_elim_inst (ctx with lctx_dfg := live) selected
        (df_at NONE result bb.bb_label n) inst)
      (MAPi (\n inst. (n,inst))
        (DROP (LENGTH bb.bb_instructions - LENGTH orig.bb_instructions)
          bb.bb_instructions)) tail) fn.fn_blocks blocks /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl original.fn_blocks = SOME orig /\
  lookup_block lbl out.fn_blocks = SOME tb /\
  LENGTH orig.bb_instructions <= LENGTH bb.bb_instructions /\
  n < LENGTH orig.bb_instructions /\
  k = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  j = EL (LENGTH tb.bb_instructions - LENGTH orig.bb_instructions + n) tb.bb_instructions ==>
  ?live selected graph rename.
    le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
    le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
    P live graph /\
    set selected SUBSET set actions /\
    (!pa. MEM pa selected ==>
      ?recv recv'. compute_phi_action recv (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) (cfg_analyze original) result
        (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
          (normalize_operand live []) (EL k bb.bb_instructions)) lbl (EL k bb.bb_instructions) = SOME (pa,recv')) /\
    j = load_elim_inst (ctx with lctx_dfg := live) selected
      (df_at NONE result lbl n) (EL k bb.bb_instructions)
Proof
  strip_tac >>
  `bb.bb_label = lbl` by metis_tac[lookup_block_label] >>
  qabbrev_tac `R = \b (idx,inst) dst. ?live selected graph rename.
    le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
    le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
    P live graph /\
    set selected SUBSET set actions /\
    (!pa. MEM pa selected ==>
      ?recv recv'. compute_phi_action recv
        (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) (cfg_analyze original) result
        (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
          (normalize_operand live []) inst) b.bb_label inst = SOME (pa,recv')) /\
    dst = load_elim_inst (ctx with lctx_dfg := live) selected
      (df_at NONE result b.bb_label idx) inst` >>
  qabbrev_tac `cut = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions` >>
  mp_tac (Q.INST [`ctx` |-> `visit`, `g` |-> `cfg_analyze original`]
    le_round_visited_block_relation) >>
  impl_tac
  >- (simp[Abbr `cut`] >>
      irule LIST_REL_mono >> goal_assum (drule_at Any) >>
      simp[Abbr `R`] >> rpt strip_tac >> qexists `tail` >> simp[]) >>
  strip_tac >>
  `tb = tb'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `tb = tb'` SUBST_ALL_TAC >>
  `LENGTH tail = LENGTH orig.bb_instructions` by
    (fs[LIST_REL_EL_EQN, LENGTH_DROP, Abbr `cut`] >> decide_tac) >>
  Q.ISPECL_THEN [`bb.bb_instructions`, `orig.bb_instructions`, `tb'.bb_instructions`,
    `phis_for_block actions lbl`, `R bb`] mp_tac
    (Q.GENL [`source`, `original`, `target`, `prefix`, `R`] le_visited_suffix_index) >>
  simp[Abbr `cut`, Abbr `R`]
QED

Theorem le_frozen_visit_at:
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  result = load_analyze ctx original /\
  collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  LIST_REL (\bb b. ?orig tail.
    lookup_block bb.bb_label original.fn_blocks = SOME orig /\
    b.bb_label = bb.bb_label /\
    b.bb_instructions = TAKE (LENGTH bb.bb_instructions - LENGTH orig.bb_instructions)
      bb.bb_instructions ++ tail /\
    LIST_REL (\(n,inst) out. ?live selected graph rename.
      le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
      le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
      set selected SUBSET set actions /\
      (!pa. MEM pa selected ==>
        ?recv recv'. compute_phi_action recv (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) (cfg_analyze original) result
          (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
            (normalize_operand live []) inst) bb.bb_label inst = SOME (pa,recv')) /\
      out = load_elim_inst (ctx with lctx_dfg := live) selected
        (df_at NONE result bb.bb_label n) inst)
      (MAPi (\n inst. (n,inst))
        (DROP (LENGTH bb.bb_instructions - LENGTH orig.bb_instructions)
          bb.bb_instructions)) tail) fn.fn_blocks blocks /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl original.fn_blocks = SOME orig /\
  lookup_block lbl out.fn_blocks = SOME tb /\
  LENGTH orig.bb_instructions <= LENGTH bb.bb_instructions /\
  n < LENGTH orig.bb_instructions /\
  k = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  j = EL (LENGTH tb.bb_instructions - LENGTH orig.bb_instructions + n) tb.bb_instructions ==>
  ?live selected graph rename.
    le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
    le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
    set selected SUBSET set actions /\
    (!pa. MEM pa selected ==>
      ?recv recv'. compute_phi_action recv (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) (cfg_analyze original) result
        (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
          (normalize_operand live []) (EL k bb.bb_instructions)) lbl (EL k bb.bb_instructions) = SOME (pa,recv')) /\
    j = load_elim_inst (ctx with lctx_dfg := live) selected
      (df_at NONE result lbl n) (EL k bb.bb_instructions)
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\(live:dfg_analysis) (graph:dfg_analysis). T`] le_frozen_visit_at_with)) >>
  gvs[]
QED

Triviality le_collected_entry_phi_not_initial:
  wf_function original /\ fn_labels fn = fn_labels original /\
  fn_entry_label original = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\
  MEM pa (FST (collect_phi_actions su m ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  bb.bb_label = pa.pa_join_lbl ==>
  pre <> []
Proof
  strip_tac >> strip_tac >>
  drule le_occ_prefix_phi_inversion >> simp[] >> strip_tac >>
  drule le_occ_prefix_phi_semantics >> strip_tac >>
  `bb.bb_label = s0.vs_current_bb` by metis_tac[lookup_block_label] >>
  metis_tac[le_collected_action_nonentry]
QED

Theorem le_frozen_entry_phi_operand:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  fn_entry_label original = SOME s0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  (!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
    ?pb'. MEM pb' fn.fn_blocks /\ pb'.bb_label = pb.bb_label /\
          def_available_at fn pb' NONE v) /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\
  le_configured_context snapshot /\ result = load_analyze snapshot original /\
  actions = FST (collect_phi_actions su m ctx (cfg_analyze original) result original fn) /\
  MEM pa actions /\ bb.bb_label = pa.pa_join_lbl /\
  compute_phi_action visit_supply m (cfg_analyze original) result key lbl inst =
    SOME (pa,visit_supply') /\
  padded_exec_equiv G u r /\ u.vs_prev_bb = r.vs_prev_bb /\
  DISJOINT G (set (fn_all_vars original)) ==>
  ?pred pairs v w.
    r.vs_prev_bb = SOME pred /\ pa.pa_phi_ops = mk_phi_ops_from_pairs pairs /\
    ALL_DISTINCT (MAP FST pairs) /\ MEM (pred,v) pairs /\
    lookup_var v r = SOME w
Proof
  strip_tac >>
  `pre <> []` by metis_tac[le_collected_entry_phi_not_initial] >>
  `compute_phi_action visit_supply m (cfg_analyze original) (load_analyze snapshot original)
    key lbl inst = SOME (pa,visit_supply')` by metis_tac[] >>
  drule_all (Q.INST [`ctx` |-> `snapshot`] le_frozen_predecessor_phi_operand) >>
  strip_tac >>
  `MEM v (fn_all_vars original)` by
    (irule le_analyze_boundary_var_source >> simp[] >>
     qexistsl [`snapshot`, `key`, `pred`, `[Var v]`] >> gvs[]) >>
  `v NOTIN G` by (fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  qexistsl [`pred`, `pairs`, `v`, `w`] >>
  fs[makeSsaCurrentWfSsaTheory.cfg_analyze_preds_distinct, padded_exec_equiv_def] >>
  metis_tac[]
QED

Theorem le_frozen_entry_phi_guarded:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  fn_entry_label original = SOME s0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  (!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
    ?pb'. MEM pb' fn.fn_blocks /\ pb'.bb_label = pb.bb_label /\
          def_available_at fn pb' NONE v) /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\
  le_configured_context snapshot /\ result = load_analyze snapshot original /\
  le_frozen_lattice_sound C original fn sites demanded ctx.lctx_addr_space result s0 /\
  actions = FST (collect_phi_actions su m ctx (cfg_analyze original) result original fn) /\
  MEM pa actions /\ bb.bb_label = pa.pa_join_lbl /\
  compute_phi_action visit_supply m (cfg_analyze original) result key lbl inst =
    SOME (pa,visit_supply') /\
  padded_exec_equiv G u r /\ u.vs_prev_bb = r.vs_prev_bb /\
  DISJOINT G (set (fn_all_vars original)) ==>
  ?pred pairs v w.
    r.vs_prev_bb = SOME pred /\ pa.pa_phi_ops = mk_phi_ops_from_pairs pairs /\
    ALL_DISTINCT (MAP FST pairs) /\ MEM (pred,v) pairs /\
    lookup_var v r = SOME w /\
    (demanded pre u key ==>
     le_key_read_at (sites pre u) ctx.lctx_addr_space key u = SOME w)
Proof
  strip_tac >>
  drule_all le_frozen_entry_phi_operand >> strip_tac >>
  qexistsl [`pred`, `pairs`, `v`, `w`] >> simp[] >>
  strip_tac >>
  `pre <> []` by metis_tac[le_collected_entry_phi_not_initial] >>
  drule_all le_frozen_predecessor_phi_value >> strip_tac >>
  rename1 `lookup_var vv u = SOME read_value` >>
  rename1 `MAP FST certified_pairs = cfg_preds_of _ _` >>
  `vv = v` by
    (`ALL_DISTINCT (MAP FST certified_pairs)` by
       fs[makeSsaCurrentWfSsaTheory.cfg_analyze_preds_distinct] >>
     metis_tac[le_resolve_phi_pairs, optionTheory.SOME_11, operand_11]) >>
  `MEM v (fn_all_vars original)` by
    (irule le_analyze_boundary_var_source >> simp[] >>
     qexistsl [`snapshot`, `key`, `pred`, `[Var v]`] >> gvs[]) >>
  `v NOTIN G` by (fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  fs[padded_exec_equiv_def] >> metis_tac[optionTheory.SOME_11]
QED

Theorem le_frozen_entry_phi_selected:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  fn_entry_label original = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\
  result = load_analyze snapshot original /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  actions = FST (collect_phi_actions su m ctx (cfg_analyze original) result original fn) /\
  MEM pa actions /\ bb.bb_label = pa.pa_join_lbl /\
  compute_phi_action visit_supply m (cfg_analyze original) result key lbl inst =
    SOME (pa,visit_supply') /\
  padded_exec_equiv G u r /\ u.vs_prev_bb = r.vs_prev_bb /\
  DISJOINT G (set (fn_all_vars original)) ==>
  ?pred pairs v w.
    r.vs_prev_bb = SOME pred /\ pa.pa_phi_ops = mk_phi_ops_from_pairs pairs /\
    ALL_DISTINCT (MAP FST pairs) /\ MEM (pred,v) pairs /\
    lookup_var v r = SOME w /\ le_key_read ctx.lctx_addr_space key u = SOME w
Proof
  strip_tac >>
  `pre <> []` by metis_tac[le_collected_entry_phi_not_initial] >>
  drule_all (SRULE [] (Q.INST [`demanded` |-> `\_ _ _. T`]
    le_frozen_predecessor_phi_value)) >> simp[] >> strip_tac >>
  qpat_x_assum `le_key_read_at _ _ _ _ = _`
    (assume_tac o SIMP_RULE (srw_ss()) [le_key_read_at_allocas] o
     CONV_RULE (DEPTH_CONV ETA_CONV)) >>
  `MEM v (fn_all_vars original)` by
    (irule le_analyze_boundary_var_source >> simp[] >>
     qexistsl [`snapshot`, `key`, `pred`, `[Var v]`] >> gvs[]) >>
  `v NOTIN G` by (fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  qexistsl [`pred`, `pairs`, `v`, `w`] >>
  fs[makeSsaCurrentWfSsaTheory.cfg_analyze_preds_distinct, padded_exec_equiv_def] >> metis_tac[]
QED

Triviality le_entry_phi_batch:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  fn_entry_label original = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\
  le_configured_context ctx /\ result = load_analyze snapshot original /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  actions = FST (collect_phi_actions su m ctx (cfg_analyze original) result original fn) /\
  lookup_block bb.bb_label
    (FST (load_elim_one su ctx (cfg_analyze original) result original fn)).fn_blocks = SOME tb /\
  padded_exec_equiv G u r /\ u.vs_prev_bb = r.vs_prev_bb /\ u.vs_labels = r.vs_labels /\
  DISJOINT G (set (fn_all_vars original)) /\ DISJOINT G (set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) /\
  (!pa key lbl inst vs vs'.
      MEM pa actions /\ bb.bb_label = pa.pa_join_lbl /\
      compute_phi_action vs m (cfg_analyze original) result key lbl inst = SOME (pa,vs') ==>
      ?pred pairs v w. r.vs_prev_bb = SOME pred /\
        pa.pa_phi_ops = mk_phi_ops_from_pairs pairs /\
        ALL_DISTINCT (MAP FST pairs) /\ MEM (pred,v) pairs /\
        lookup_var v r = SOME w /\ reads key w) ==>
  ?q. eval_phis r tb.bb_instructions = OK q /\ padded_exec_equiv G p q /\
    q.vs_current_bb = r.vs_current_bb /\ q.vs_inst_idx = r.vs_inst_idx /\
    q.vs_prev_bb = r.vs_prev_bb /\ q.vs_labels = r.vs_labels /\
    (!pa key lbl inst visit_supply visit_supply'.
      MEM pa actions /\ bb.bb_label = pa.pa_join_lbl /\
      compute_phi_action visit_supply m (cfg_analyze original) result key lbl inst =
        SOME (pa,visit_supply') ==>
      ?w. reads key w /\
          lookup_var pa.pa_phi_out q = SOME w) /\
    (!pa. MEM pa actions /\ bb.bb_label <> pa.pa_join_lbl ==>
      lookup_var pa.pa_phi_out q = lookup_var pa.pa_phi_out r)
Proof
  strip_tac >>
  drule le_occ_prefix_phi_semantics >> strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb /\ MEM bb fn.fn_blocks` by
    metis_tac[lookup_block_label, lookup_block_MEM] >>
  `le_phi_prefix tb.bb_instructions =
    phis_for_block actions bb.bb_label ++ le_phi_prefix bb.bb_instructions` by
    metis_tac[le_round_phi_prefix] >>
  `!j. MEM j (le_phi_prefix bb.bb_instructions) ==> MEM j bb.bb_instructions` by
    (simp[loadElimOccurrenceCoverageTheory.le_phi_prefix_take] >> metis_tac[MEM_TAKE]) >>
  `!j. MEM j (le_phi_prefix bb.bb_instructions) ==>
    eval_one_phi u j = eval_one_phi r j` by
    (rpt strip_tac >> irule le_eval_one_phi_agreement >> simp[] >>
     rpt strip_tac >>
     `MEM v (fn_all_vars fn)` by metis_tac[inst_operand_var_in_fn_all_vars] >>
     fs[DISJOINT_DEF, EXTENSION, padded_exec_equiv_def] >> metis_tac[]) >>
  `!j. MEM j (phis_for_block actions bb.bb_label) ==>
    ?v w. eval_one_phi r j = SOME (v,w) /\ v IN G` by
    (rpt strip_tac >> drule phis_for_block_member >> strip_tac >>
     qpat_assum `actions = _` (fn eq => qpat_assum `MEM pa actions`
       (strip_assume_tac o MATCH_MP collect_phi_actions_member o PURE_REWRITE_RULE [eq])) >>
     `bb.bb_label = pa.pa_join_lbl` by simp[] >>
     qpat_x_assum `!pa key lbl inst vs vs'. _ ==> _` drule_all >> strip_tac >>
     qexistsl [`pa.pa_phi_out`, `w`] >> simp[] >>
     irule le_generated_phi_eval >> simp[] >>
     qexistsl [`pairs`, `v`] >> simp[]) >>
  drule_all le_eval_phis_prepend_fresh >> strip_tac >>
  rename1 `eval_phis r tb.bb_instructions = OK q` >>
  `eval_phis r (phis_for_block actions bb.bb_label ++ bb.bb_instructions) = OK q` by
    (`le_phi_prefix (phis_for_block actions bb.bb_label ++ bb.bb_instructions) =
        le_phi_prefix tb.bb_instructions` by
       (irule EQ_TRANS >>
        qexists_tac `phis_for_block actions bb.bb_label ++ le_phi_prefix bb.bb_instructions` >>
        simp[] >> irule le_phi_prefix_append >>
        simp[phis_for_block_def, EVERY_MAP, EVERY_FILTER]) >>
     drule le_eval_phis_prefix_eq >> disch_then (qspec_then `r` assume_tac) >> simp[]) >>
  qexists_tac `q` >> simp[] >>
  qpat_assum `eval_phis r tb.bb_instructions = OK q`
    (strip_assume_tac o MATCH_MP le_snapshot_batch_controls o
     REWRITE_RULE [le_eval_phis_snapshot]) >>
  simp[] >>
  `ALL_DISTINCT (MAP (\a. a.pa_phi_out) actions)` by
    simp[le_collected_action_outputs_distinct] >>
  conj_tac
  >- (rpt strip_tac >>
      `MEM pa actions` by gvs[] >>
      qpat_x_assum `!pa key lbl inst vs vs'. _ ==> _`
        (qspecl_then [`pa`, `key`, `lbl`, `inst`, `visit_supply`, `visit_supply'`] mp_tac) >>
      impl_tac >- simp[] >> strip_tac >>
      qexists_tac `w` >> simp[] >>
      irule le_phi_action_capture >>
      qexistsl [`actions`, `bb.bb_label`, `pairs`, `pred`,
        `bb.bb_instructions`, `r`, `v`] >> simp[]) >>
  rpt strip_tac >>
  `MEM pa actions` by gvs[] >>
  `pa.pa_phi_out NOTIN le_phi_outputs bb.bb_instructions` by
    (`~MEM pa.pa_phi_out (fn_all_vars fn)` by
       (fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
     fs[le_phi_outputs_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     metis_tac[inst_output_in_fn_all_vars]) >>
  `pa.pa_phi_out NOTIN le_phi_outputs
    (phis_for_block actions bb.bb_label ++ bb.bb_instructions)` by
    (irule le_selected_output_other_join >> simp[]) >>
  qpat_assum `eval_phis r (phis_for_block _ _ ++ _) = OK q`
    (mp_tac o MATCH_MP le_eval_phis_event) >>
  simp[loadElimHistoryHelpersTheory.le_framed_history_def] >> metis_tac[]
QED

Theorem le_frozen_entry_phi_batch:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  fn_entry_label original = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\
  le_configured_context ctx /\ result = load_analyze snapshot original /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  actions = FST (collect_phi_actions su m ctx (cfg_analyze original) result original fn) /\
  lookup_block bb.bb_label
    (FST (load_elim_one su ctx (cfg_analyze original) result original fn)).fn_blocks = SOME tb /\
  padded_exec_equiv G u r /\ u.vs_prev_bb = r.vs_prev_bb /\ u.vs_labels = r.vs_labels /\
  DISJOINT G (set (fn_all_vars original)) /\ DISJOINT G (set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) ==>
  ?q. eval_phis r tb.bb_instructions = OK q /\ padded_exec_equiv G p q /\
    q.vs_current_bb = r.vs_current_bb /\ q.vs_inst_idx = r.vs_inst_idx /\
    q.vs_prev_bb = r.vs_prev_bb /\ q.vs_labels = r.vs_labels /\
    (!pa key lbl inst visit_supply visit_supply'.
      MEM pa actions /\ bb.bb_label = pa.pa_join_lbl /\
      compute_phi_action visit_supply m (cfg_analyze original) result key lbl inst =
        SOME (pa,visit_supply') ==>
      ?w. le_key_read ctx.lctx_addr_space key u = SOME w /\
          lookup_var pa.pa_phi_out q = SOME w) /\
    (!pa. MEM pa actions /\ bb.bb_label <> pa.pa_join_lbl ==>
      lookup_var pa.pa_phi_out q = lookup_var pa.pa_phi_out r)
Proof
  strip_tac >>
  `!pa key lbl inst vs vs'.
      MEM pa actions /\ bb.bb_label = pa.pa_join_lbl /\
      compute_phi_action vs m (cfg_analyze original) result key lbl inst = SOME (pa,vs') ==>
      ?pred pairs v w. r.vs_prev_bb = SOME pred /\
        pa.pa_phi_ops = mk_phi_ops_from_pairs pairs /\
        ALL_DISTINCT (MAP FST pairs) /\ MEM (pred,v) pairs /\
        lookup_var v r = SOME w /\ le_key_read ctx.lctx_addr_space key u = SOME w` by
    (rpt strip_tac >>
     drule_all le_frozen_entry_phi_selected >> simp[]) >>
  mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV)
    (Q.INST [`reads` |-> `\key w. le_key_read ctx.lctx_addr_space key u = SOME w`]
      le_entry_phi_batch)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Theorem le_frozen_entry_phi_batch_guarded:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  fn_entry_label original = SOME s0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  (!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
    ?pb'. MEM pb' fn.fn_blocks /\ pb'.bb_label = pb.bb_label /\
          def_available_at fn pb' NONE v) /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\
  le_configured_context ctx /\ le_configured_context snapshot /\
  result = load_analyze snapshot original /\
  le_frozen_lattice_sound C original fn sites demanded
    ctx.lctx_addr_space result s0 /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  actions = FST (collect_phi_actions su m ctx (cfg_analyze original) result original fn) /\
  lookup_block bb.bb_label
    (FST (load_elim_one su ctx (cfg_analyze original) result original fn)).fn_blocks = SOME tb /\
  padded_exec_equiv G u r /\ u.vs_prev_bb = r.vs_prev_bb /\ u.vs_labels = r.vs_labels /\
  DISJOINT G (set (fn_all_vars original)) /\ DISJOINT G (set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) ==>
  ?q. eval_phis r tb.bb_instructions = OK q /\ padded_exec_equiv G p q /\
    q.vs_current_bb = r.vs_current_bb /\ q.vs_inst_idx = r.vs_inst_idx /\
    q.vs_prev_bb = r.vs_prev_bb /\ q.vs_labels = r.vs_labels /\
    (!pa key lbl inst visit_supply visit_supply'.
      MEM pa actions /\ bb.bb_label = pa.pa_join_lbl /\
      compute_phi_action visit_supply m (cfg_analyze original) result key lbl inst =
        SOME (pa,visit_supply') ==>
      ?w. lookup_var pa.pa_phi_out q = SOME w /\
          (demanded pre u key ==> le_key_read_at (sites pre u) ctx.lctx_addr_space key u = SOME w)) /\
    (!pa. MEM pa actions /\ bb.bb_label <> pa.pa_join_lbl ==>
      lookup_var pa.pa_phi_out q = lookup_var pa.pa_phi_out r)
Proof
  strip_tac >>
  `!pa key lbl inst vs vs'.
      MEM pa actions /\ bb.bb_label = pa.pa_join_lbl /\
      compute_phi_action vs m (cfg_analyze original) result key lbl inst = SOME (pa,vs') ==>
      ?pred pairs v w. r.vs_prev_bb = SOME pred /\
        pa.pa_phi_ops = mk_phi_ops_from_pairs pairs /\
        ALL_DISTINCT (MAP FST pairs) /\ MEM (pred,v) pairs /\
        lookup_var v r = SOME w /\
        (demanded pre u key ==> le_key_read_at (sites pre u) ctx.lctx_addr_space key u = SOME w)` by
    (rpt strip_tac >> drule_all le_frozen_entry_phi_guarded >> simp[]) >>
  mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) (Q.INST [`reads` |->
    `\key w. demanded pre u key ==> le_key_read_at (sites pre u) ctx.lctx_addr_space key u = SOME w`]
    le_entry_phi_batch)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[] >> metis_tac[]
QED

Theorem le_frozen_round_source_phis:
  le_configured_context ctx /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks =
    SOME tb /\
  padded_exec_equiv G u r /\ u.vs_prev_bb = r.vs_prev_bb /\
  u.vs_labels = r.vs_labels /\ DISJOINT G (set (fn_all_vars fn)) /\
  eval_phis r tb.bb_instructions = OK q ==>
  ?p. eval_phis u bb.bb_instructions = OK p
Proof
  strip_tac >>
  qabbrev_tac `actions = FST (collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn)` >>
  `le_phi_prefix tb.bb_instructions =
    phis_for_block actions lbl ++ le_phi_prefix bb.bb_instructions` by
    (mp_tac (Q.INST [`su` |-> `su`, `ctx` |-> `ctx`, `g` |-> `g`,
      `result` |-> `result`, `original` |-> `original`, `fn` |-> `fn`] le_round_phi_prefix) >>
     simp[Abbr `actions`]) >>
  irule le_eval_phis_suffix_success >>
  qexistsl [`phis_for_block actions lbl`, `q`, `r`, `tb.bb_instructions`] >>
  simp[] >> rpt strip_tac >>
  irule le_eval_one_phi_agreement >> simp[] >> rpt strip_tac >>
  `MEM bb fn.fn_blocks /\ MEM j bb.bb_instructions` by
    (fs[loadElimOccurrenceCoverageTheory.le_phi_prefix_take] >>
     metis_tac[MEM_TAKE, lookup_block_MEM]) >>
  `MEM v (fn_all_vars fn)` by metis_tac[inst_operand_var_in_fn_all_vars] >>
  fs[padded_exec_equiv_def, IN_DISJOINT] >> metis_tac[]
QED

Theorem le_frozen_aligned_phi_occurrence:
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_pre oe) (le_occ_pre e) /\
    (le_occ_pre oe).vs_prev_bb = (le_occ_pre e).vs_prev_bb)
    oes (pre ++ PhiOcc bb u p :: suffix) ==>
  ?opre ob ou oq osuffix.
    oes = opre ++ PhiOcc ob ou oq :: osuffix /\ LENGTH opre = LENGTH pre /\
    ob.bb_label = bb.bb_label /\ padded_exec_equiv G ou u /\
    ou.vs_prev_bb = u.vs_prev_bb /\
    ((!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> bb.bb_label) ==>
     !b x y. MEM (PhiOcc b x y) osuffix ==> b.bb_label <> ob.bb_label)
Proof
  simp[LIST_REL_SPLIT2, LIST_REL_CONS2, PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  rename1 `le_frozen_occ_coordinates original fn oe (PhiOcc bb u p)` >>
  namedCases_on `oe` ["ob n fuel ou oq", "ob ou oq"] >>
  fs[le_frozen_occ_coordinates_def, le_occ_pre_def] >>
  rename1 `LIST_REL _ opre pre` >> rename1 `LIST_REL _ osuffix suffix` >>
  qexistsl [`opre`, `ob`, `ou`, `oq`, `osuffix`] >>
  simp[] >> conj_tac >- metis_tac[LIST_REL_LENGTH] >>
  rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
  rename1 `MEM e suffix` >>
  namedCases_on `e` ["lb n fuel s t", "lb s t"] >>
  fs[le_frozen_occ_coordinates_def] >> metis_tac[]
QED

Theorem le_frozen_lattice_sound_aligned:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  le_frozen_lattice_sound C original original osites odemanded
    ctx.lctx_addr_space (load_analyze ctx original) os0 /\
  DISJOINT G (set (fn_all_vars original)) /\
  (!oe e. paired oe e ==>
    le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_pre oe) (le_occ_pre e) /\
    (le_occ_pre oe).vs_prev_bb = (le_occ_pre e).vs_prev_bb) /\
  (!oes es os s. LIST_REL paired oes es /\ padded_exec_equiv G os s ==>
    osites oes os = sites es s /\
    !key. demanded es s key ==> odemanded oes os key) /\
  (!es i s. le_occ_prefix C fn s0 es i s /\
    ((?key. demanded es s key) \/
     ?pre bb u p key. es = pre ++ [PhiOcc bb u p] /\ pre <> [] /\ demanded pre u key) ==>
    ?oes oi os bb ob.
      le_occ_prefix C original os0 oes oi os /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block os.vs_current_bb original.fn_blocks = SOME ob /\
      os.vs_current_bb = s.vs_current_bb /\
      s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH ob.bb_instructions +
        os.vs_inst_idx /\
      os.vs_inst_idx < LENGTH ob.bb_instructions /\ padded_exec_equiv G os s /\
      LIST_REL paired oes es) ==>
  le_frozen_lattice_sound C original fn sites demanded
    ctx.lctx_addr_space (load_analyze ctx original) s0
Proof
  strip_tac >>
  `!oes es. LIST_REL paired oes es ==>
    LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
      padded_exec_equiv G (le_occ_pre oe) (le_occ_pre e) /\
      (le_occ_pre oe).vs_prev_bb = (le_occ_pre e).vs_prev_bb) oes es` by
    (rpt strip_tac >> irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]) >>
  simp[le_frozen_lattice_sound_def] >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- suspend "point" >- suspend "join" >> suspend "pred"
QED

Resume le_frozen_lattice_sound_aligned[point]:
  qpat_assum `!es i s. le_occ_prefix C fn s0 es i s /\ _ ==> _`
    (qspecl_then [`h`, `i`, `s`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `ob = orig /\ n = os.vs_inst_idx` by gvs[] >>
  `osites oes os = sites h s /\ odemanded oes os key` by metis_tac[] >>
  gvs[] >> irule le_frozen_aligned_singleton_current >> simp[] >>
  qexistsl [`C`, `G`, `ob`, `odemanded`, `oes`, `oi`, `original`, `os`, `os0`, `osites`] >>
  simp[]
QED

Resume le_frozen_lattice_sound_aligned[join]:
  qpat_assum `!es i s. le_occ_prefix C fn s0 es i s /\ _ ==> _`
    (qspecl_then [`pre ++ PhiOcc join u p :: suffix`, `i`, `s`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `ob = orig /\ n = os.vs_inst_idx` by gvs[] >>
  `osites oes os = sites (pre ++ PhiOcc join u p :: suffix) s /\ odemanded oes os key` by metis_tac[] >>
  gvs[] >>
  `LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
     padded_exec_equiv G (le_occ_pre oe) (le_occ_pre e) /\
     (le_occ_pre oe).vs_prev_bb = (le_occ_pre e).vs_prev_bb)
     oes (pre ++ PhiOcc join u p :: suffix)` by metis_tac[] >>
  drule_all le_frozen_aligned_phi_occurrence >> strip_tac >>
  rename1 `oes = opre ++ PhiOcc oj ou oq :: osuffix` >>
  `LIST_REL paired opre pre` by suspend "join_paired" >>
  `osites opre ou = sites pre u` by metis_tac[] >>
  `!v. key = LK_Op (Var v) ==> v NOTIN G` by suspend "join_key" >>
  `le_key_read_at (sites pre u) ctx.lctx_addr_space key u =
     le_key_read_at (osites opre ou) ctx.lctx_addr_space key ou /\
   le_key_read_at (sites (pre ++ PhiOcc join u p :: suffix) s) ctx.lctx_addr_space key s =
     le_key_read_at (osites oes os) ctx.lctx_addr_space key os` by
    (conj_tac >> irule le_padded_exec_key_read_at >> simp[] >> metis_tac[]) >>
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [le_frozen_lattice_sound_def]) >>
  disch_then (qspecl_then [`oes`, `oi`, `os`, `ob`, `ob`, `os.vs_inst_idx`, `key`, `vs`,
    `opre`, `oj`, `ou`, `oq`, `osuffix`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Resume le_frozen_lattice_sound_aligned[join_paired]:
  qpat_x_assum `LIST_REL paired oes _` mp_tac >>
  qpat_assum `oes = _` (fn th => PURE_REWRITE_TAC [th]) >>
  simp[LIST_REL_APPEND_EQ]
QED

Resume le_frozen_lattice_sound_aligned[join_key]:
  rpt strip_tac >>
  `fn_reachable original ob.bb_label` by
    metis_tac[lookup_block_label, le_occ_prefix_reachable] >>
  `MEM v (fn_all_vars original)` by
    (irule le_frozen_point_key_var_source >> simp[] >>
     qexistsl [`ob`, `ctx`, `os.vs_inst_idx`, `vs`] >>
     fs[lookup_block_MEM] >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
  fs[IN_DISJOINT] >> metis_tac[]
QED

Resume le_frozen_lattice_sound_aligned[pred]:
  `?j. le_occ_prefix C fn s0 (pre ++ [PhiOcc bb u p]) j
     (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    metis_tac[le_occ_prefix_phi_split] >>
  qpat_assum `!es i s. le_occ_prefix C fn s0 es i s /\ _ ==> _`
    (qspecl_then [`pre ++ [PhiOcc bb u p]`, `j`,
      `p with vs_inst_idx := phi_prefix_length bb.bb_instructions`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
     padded_exec_equiv G (le_occ_pre oe) (le_occ_pre e) /\
     (le_occ_pre oe).vs_prev_bb = (le_occ_pre e).vs_prev_bb)
     oes (pre ++ PhiOcc bb u p :: [])` by metis_tac[] >>
  drule_all le_frozen_aligned_phi_occurrence >> strip_tac >>
  rename1 `oes = opre ++ PhiOcc oj ou oq :: osuffix` >>
  `opre <> [] /\ ou.vs_prev_bb = SOME pred` by (Cases_on `opre` >> gvs[]) >>
  `LIST_REL paired opre pre` by suspend "pred_paired" >>
  `osites opre ou = sites pre u /\ odemanded opre ou key` by metis_tac[] >>
  `!v. key = LK_Op (Var v) ==> v NOTIN G` by suspend "pred_key" >>
  `!v. op = Var v ==> v NOTIN G` by
    (rpt strip_tac >>
     `MEM v (fn_all_vars original)` by
       (irule le_analyze_boundary_var_source >> simp[] >>
        qexistsl [`ctx`, `key`, `pred`, `[op]`] >> simp[]) >>
     fs[IN_DISJOINT] >> metis_tac[]) >>
  `le_key_read_at (sites pre u) ctx.lctx_addr_space key u =
     le_key_read_at (osites opre ou) ctx.lctx_addr_space key ou` by
    (irule le_padded_exec_key_read_at >> simp[] >> metis_tac[]) >>
  `eval_operand op u = eval_operand op ou` by
    (irule EQ_SYM >> irule (Q.INST [`V` |-> `G`] le_padded_operand_agreement) >>
     fs[padded_exec_equiv_def] >> metis_tac[]) >>
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [le_frozen_lattice_sound_def]) >>
  disch_then (qspecl_then [`oes`, `oi`, `os`, `opre`, `oj`, `ou`, `oq`, `osuffix`,
    `pred`, `key`, `op`] mp_tac) >> simp[]
QED

Resume le_frozen_lattice_sound_aligned[pred_paired]:
  qpat_x_assum `LIST_REL paired oes _` mp_tac >>
  qpat_assum `oes = _` (fn th => PURE_REWRITE_TAC [th]) >>
  simp[LIST_REL_APPEND_EQ]
QED

Resume le_frozen_lattice_sound_aligned[pred_key]:
  rpt strip_tac >>
  `le_occ_prefix C original os0 (opre ++ PhiOcc oj ou oq :: osuffix) oi os` by gvs[] >>
  drule_all le_occ_prefix_phi_predecessor >> strip_tac >>
  `prev.bb_label = pred /\ t.vs_current_bb = pred` by metis_tac[lookup_block_label,
     optionTheory.SOME_11] >>
  `MEM pred (cfg_analyze original).cfg_dfs_pre` by metis_tac[le_occ_prefix_dfs] >>
  `FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original) pred
    (LENGTH prev.bb_instructions))) key = SOME [op]` by
    metis_tac[le_analyze_boundary_at_exit] >>
  `MEM v (fn_all_vars original)` by
    (irule le_frozen_point_key_var_source >> simp[] >>
     qexistsl [`prev`, `ctx`, `LENGTH prev.bb_instructions`, `[op]`] >>
     simp[] >> metis_tac[lookup_block_MEM, le_occ_prefix_reachable]) >>
  fs[IN_DISJOINT] >> metis_tac[]
QED
Finalise le_frozen_lattice_sound_aligned
