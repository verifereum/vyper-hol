Theory concretizeLayoutCanonicalContract
Ancestors concretizeLayoutCutSafe frameGasEvents concretizeLayoutCanonicalBaseCertificate concretizeLayoutCanonicalBlock
  concretizeLayoutCanonicalCallReturn concretizeLayoutCanonicalDeferredExit
  concretizeLayoutCanonicalRunNext concretizeLayoutCanonicalRunHalt
  concretizeLayoutCanonicalRunExit frameSelectedSimulation concretizePtrDallocaNoEom

Theorem layout_stage_eom_defined:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions ==>
  ?eom. max_live_eom C' = SOME eom
Proof
  strip_tac >> Cases_on `max_live_eom C'` >> simp[] >>
  drule_all ptr_dalloca_stage_no_eom_empty >> strip_tac >>
  gvs[o1PassContractTheory.ctx_pass_stage_def, o2PassContractTheory.o1_ctx_shape_at_def,
     venomWfTheory.ctx_wf_def, venomWfTheory.ctx_has_entry_def,
     venomInstTheory.ctx_fn_names_def]
QED

(* The nine certificates of the selected simulation contract for the
   canonical layout relations, with the deferred step outcome. *)
Theorem layout_canonical_simulation_contract_fuel_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C qend /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs0.vs_initial_fmp) /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\ es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 /\
  joint_trace vs0 C q0 es qs qend ==>
  selected_simulation_contract_fuel C C' q0 path
    (layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend)
    (layout_canonical_EB D lo vs0 C C' q0 es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (events_OS C C' (layout_deferred_OS D lo vs0 C C' q0 path es qs ass qend))
    (events_OB C C' (layout_canonical_OB D lo vs0 C C' q0 es qs ass qend))
    (events_OutR C C' (layout_canonical_OutR D lo vs0 C C' q0 es qs ass qend))
Proof
  strip_tac >> drule_all layout_stage_eom_defined >> strip_tac >>
  rewrite_tac[selected_simulation_contract_fuel_def] >>
  rpt conj_tac
  >- (irule layout_canonical_base_certificate_fuel_headroom_static >> metis_tac[])
  >- (irule layout_canonical_call_return_certificate_fuel >> metis_tac[])
  >- (irule layout_deferred_call_exit_certificate_fuel >> metis_tac[])
  >- simp[layout_canonical_term_certificate_fuel]
  >- (irule layout_canonical_next_certificate_fuel >> metis_tac[])
  >- (irule layout_canonical_block_exit_certificate_fuel >> metis_tac[])
  >- (irule layout_canonical_run_next_certificate_fuel_headroom_static >> metis_tac[])
  >- (irule layout_canonical_run_halt_certificate_fuel_headroom_static >> metis_tac[])
  >> irule layout_canonical_run_exit_certificate_fuel_headroom_static >> metis_tac[]
QED

val _ = export_theory();
