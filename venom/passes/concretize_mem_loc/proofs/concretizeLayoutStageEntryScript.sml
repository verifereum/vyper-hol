Theory concretizeLayoutStageEntry
Ancestors concretizeLayoutCanonicalDriver concretizeLayoutStagePairing
  frameActivationSeparation fmpAnalysisProps concretizeMemLocDefs

(* Initialize the canonical relation with the actual scheduled output,
   retaining the successful layout instead of replacing the function record. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule_all layout_stage_row_produce >> strip_tac >>
  `fn.fn_name = name` by metis_tac[fmpAnalysisPropsTheory.lookup_function_name] >>
  `MEM fn C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `p.vs_allocas = FEMPTY` by metis_tac[enters_block_allocation_frame] >>
  qexistsl [`out`, `layout.cl_positions`] >> simp[] >>
  `layout_driver_row C' fn out layout.cl_positions` by
    (simp[layout_driver_row_def] >> metis_tac[]) >>
  simp[] >> irule layout_canonical_run_initial >>
  goal_assum (drule_at Any) >> simp[] >>
  gvs[layout_stage_row_def, apply_context_concretize_layout_def,
    apply_concretize_layout_def] >> metis_tac[]
QED
*)
Theorem layout_stage_entry_initial:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  lookup_function name C.ctx_functions = SOME fn /\
  fn.fn_eom = NONE /\ EVERY bb_well_formed fn.fn_blocks /\
  enters_block fn s p /\ s.vs_allocas = FEMPTY /\
  joint_trace vs0 C q0 es qs qend /\
  q0 = JointConfig [] [] FEMPTY entry_taint fn inst p [] FEMPTY hs h /\
  EL 0 ass = [([],FEMPTY)] ==>
  ?fn' positions ctx reserved layout a.
    lookup_function name C'.ctx_functions = SOME fn' /\
    positions = layout.cl_positions /\
    layout_stage_row ctx reserved fn
      (fn' with fn_bb_eom := fn.fn_bb_eom) layout /\
    MEM fn C.ctx_functions /\ enters_block fn' s p /\
    layout_canonical_ready vs0 C q0 es qs ass qend q0 0 a p /\
    layout_ordinary_state D lo C' q0 es qs a p p /\ control_agree p p
Proof
  strip_tac >> drule_all layout_stage_row_produce >> strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `p.vs_allocas = FEMPTY` by metis_tac[enters_block_allocation_frame] >>
  `laid_out = apply_context_concretize_layout observed.cu_context layout fn` by
    fs[layout_stage_row_def] >>
  `out.fn_blocks = (concretize_function_with_positions layout.cl_positions fn).fn_blocks` by
    (Cases_on `observed.cu_context.ctx_entry = SOME fn.fn_name` >>
     fs[apply_context_concretize_layout_def, apply_concretize_layout_def]) >>
  `(out with fn_bb_eom := fn.fn_bb_eom) = laid_out` by
    (Cases_on `observed.cu_context.ctx_entry = SOME fn.fn_name` >>
     fs[apply_context_concretize_layout_def, apply_concretize_layout_def,
        concretize_function_with_positions_def, passSharedDefsTheory.clear_nops_function_def,
        passTransformTheory.function_map_transform_def,
        venomInstTheory.ir_function_component_equality]) >>
  drule_all concretizeLayoutCanonicalIndexTheory.layout_canonical_initial_enters_entry >>
  disch_then (qspecl_then [`layout.cl_positions`, `lo`] mp_tac) >>
  disch_then (qspecl_then [`ARB`, `D`, `C'`] strip_assume_tac) >>
  `enters_block out s p` by fs[contextCodegenRelTheory.enters_block_def] >>
  qexistsl [`out`, `layout.cl_positions`, `observed.cu_context`,
    `observed.cu_context.ctx_global_reserved`, `layout`, `b`] >>
  gvs[layout_canonical_ready_def, layout_driver_indexed_def,
      concretizeLayoutPhaseOriginTheory.layout_ordinary_entry_def,
      concretizeLayoutScopedPhaseTheory.layout_scoped_phi_link_def,
      concretizeLayoutPhaseComposeTheory.layout_phase_pending_def,
      frameControlAgreementTheory.control_agree_def]
QED

val _ = export_theory();
