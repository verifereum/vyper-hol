Theory loadElimReachedSourceAgreement
Ancestors cfgTransformProofs
  loadElimReachedAvailability loadElimSingletonSuffix
  loadElimTransferProvenance cfgNormBase cfgTransform
  loadElimActionFreshness loadElimOccurrence loadElimActualGeneration
  loadElimExitCurrentness loadElimPhiCapture venomExecProofs list finite_map pred_set
  o2RootOccurrence

Theorem le_generating_var_source:
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  le_transfer_generates ctx inst key (Var v) ==>
  MEM v (fn_all_vars fn)
Proof
  strip_tac >> fs[le_transfer_generates_def] >>
  metis_tac[inst_output_in_fn_all_vars, inst_operand_var_in_fn_all_vars, MEM]
QED

Theorem le_occ_prefix_singleton_source_var:
  le_occ_prefix C fn s0 es i s /\
  wf_function fn /\ fn_inst_wf fn /\ le_configured_context ctx /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key = SOME [Var v] ==>
  MEM v (fn_all_vars fn)
Proof
  strip_tac >> drule_all le_occ_prefix_singleton_suffix >> strip_tac >>
  `MEM (StepOcc bb n fuel u t) es` by simp[MEM_APPEND] >>
  drule_all le_occ_step_static >> strip_tac >>
  irule le_generating_var_source >> metis_tac[EL_MEM]
QED

Theorem le_occ_prefix_exit_singleton_source_var:
  le_occ_prefix C fn s0 es i s /\
  wf_function fn /\ fn_inst_wf fn /\ le_configured_context ctx /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  is_terminator i.inst_opcode /\
  FLOOKUP (unwrap_load_lattice
    (df_boundary NONE (load_analyze ctx fn) s.vs_current_bb)) key = SOME [Var v] ==>
  MEM v (fn_all_vars fn)
Proof
  strip_tac >>
  `active_inst fn i s` by metis_tac[le_occ_prefix_active] >>
  drule_all le_active_terminator_end >> strip_tac >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[le_occ_prefix_dfs] >>
  `FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
    s.vs_current_bb (LENGTH bb.bb_instructions))) key = SOME [Var v]` by
    (irule le_analyze_singleton_exit >> simp[] >> metis_tac[]) >>
  `FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
    s.vs_current_bb s.vs_inst_idx)) key = SOME [Var v]` by
    (`FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
        s.vs_current_bb s.vs_inst_idx)) key = SOME [Var v] \/
      le_transfer_generates ctx (EL s.vs_inst_idx bb.bb_instructions) key (Var v)` by
       (irule le_analyze_singleton_step >> simp[] >> metis_tac[]) >>
     metis_tac[le_configured_terminator_no_generation]) >>
  irule le_occ_prefix_singleton_source_var >> metis_tac[]
QED

(* A selected incoming variable belongs to the current source domain.
   No global convention for generated names is needed at this boundary. *)
