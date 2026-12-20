Theory loadElimStructuralAvailability
Ancestors
  loadElimStructuralCurrentness loadElimReachedAvailability
  loadElimReachedNormalize loadElimSingletonCurrentness loadElimExitCurrentness
  loadElimOccurrence loadElimOperandValidity loadElimDefs
  loadElimActualGeneration loadElimOccurrenceCoverage loadElimSingletonSuffix
  loadElimOccurrencePredecessor loadElimAssignSemantics venomExecProofs
  loadElimKeyRead loadElimKeyReadOperational
  venomExecSemantics venomState venomInst finite_map list rich_list venomWf
  o2RootOccurrence singleUseExpansionSupplySim loadElimLastWriter

Theorem le_occ_prefix_boundary_operand_defined:
  wf_function fn /\ fn_inst_wf fn /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 h inst s /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  is_terminator inst.inst_opcode /\ step_inst fuel C inst s = OK t /\
  def_available_at fn bb NONE v ==>
  ?w. lookup_var v t = SOME w
Proof
  strip_tac >>
  `active_inst fn inst s` by metis_tac[le_occ_prefix_active] >>
  drule_all le_active_terminator_end >> strip_tac >>
  `inst = LAST bb.bb_instructions` by
    (gvs[] >> Cases_on `bb.bb_instructions` >> gvs[LAST_EL]) >>
  `def_available_at fn bb (SOME inst) v` by
    metis_tac[sue_available_before_terminator, lookup_block_MEM] >>
  `inst.inst_opcode <> PHI` by
    (strip_tac >> gvs[is_terminator_def]) >>
  drule_all le_occ_available_last_writer >> strip_tac >>
  drule_all le_occ_valid_writer_defined >> strip_tac >>
  `eval_operand (Var v) t = eval_operand (Var v) s` by
    metis_tac[le_terminator_operand] >>
  fs[eval_operand_def, optionTheory.IS_SOME_EXISTS] >> metis_tac[]
QED

Theorem le_occ_prefix_singleton_available_structural:
  le_occ_prefix C fn s0 es i s /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME [op] ==>
  ?w. eval_operand op s = SOME w
Proof
  strip_tac >>
  drule_all le_occ_prefix_singleton_suffix >> strip_tac >>
  qpat_x_assum `es = _` SUBST_ALL_TAC >>
  `le_occ_valid C fn (StepOcc bb n fuel u t)` by
    (irule le_occ_prefix_member >> metis_tac[MEM_APPEND, MEM]) >>
  `step_inst fuel C (EL n bb.bb_instructions) u = OK t` by
    fs[le_occ_valid_def] >>
  `?w. eval_operand op t = SOME w` by
    metis_tac[le_configured_generation_available] >>
  `!v. op = Var v ==> EVERY (\q. v NOTIN le_occ_writes q) suffix` by
    (rpt strip_tac >> qpat_x_assum `op = _` SUBST_ALL_TAC >>
     drule_all le_singleton_suffix_value_no_writes >> simp[]) >>
  `le_occ_post (StepOcc bb n fuel u t) = t` by simp[le_occ_post_def] >>
  `eval_operand op s = eval_operand op t` by
    (namedCases_on `op` ["lit", "v", "lbl"]
     >- fs[eval_operand_def]
     >- (fs[eval_operand_def] >> metis_tac[le_occ_prefix_suffix_lookup]) >>
     metis_tac[le_occ_prefix_suffix_label]) >>
  metis_tac[]
QED
