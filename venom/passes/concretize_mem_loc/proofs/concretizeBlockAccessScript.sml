Theory concretizeBlockAccess
Ancestors
  o2UnitShapeDefs
  o2ConcretizeSharedPilotScratch
  concretizeAnalysisMetadataSchedule[qualified]
  concretizeStageBlockEnd concretizePtrStagePlacements concretizePtrPlacementBounds
  concretizePtrDallocaEndpointDemands concretizePtrDallocaDisciplineTransport
  concretizePtrDallocaGhostInterface concretizePtrPrefixLedger concretizePtrOwnerPath
  o1PassContract venomWf venomInst ptrDiscipline memLocDefs finite_map pred_set words

Theorem concretize_block_access:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
                     code_layout_valid vs) /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\ EVERY ssa_form C.ctx_functions /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\
  global_reserved_end C.ctx_global_reserved 0 = SOME global_end /\
  ptr_observation_reachable vs C a /\
  ptr_source_ownership vs C h a tokens registry births PT TG saved /\
  ptr_stage_placements C' positions /\
  C.ctx_entry = SOME entry /\ lookup_function entry C'.ctx_functions = SOME output /\
  FLOOKUP output.fn_bb_eom (ptr_owner_view 0 a).cf_state.vs_current_bb = SOME bound /\
  fn_ptr_ok P a.po_fn /\ MEM a.po_inst (fn_insts a.po_fn) /\ inst_wf a.po_inst /\
  opaque_use_ok a.po_fn /\ label_positions_ok a.po_inst /\
  ptr_ledger_erases (dyn_floor C vs) births TG a.po_prov /\
  FDOM a.po_prov SUBSET fn_pv P a.po_fn /\
  ptr_mixed_vars births positions TG a.po_taint a.po_fn at.po_fn a.po_state at.po_state /\
  a.po_state.vs_labels = at.po_state.vs_labels /\
  taint_ok a.po_fn a.po_taint a.po_inst a.po_state /\
  access_ok lo a.po_prov a.po_fn a.po_inst a.po_state /\
  ~in_revert_forward a.po_fn a.po_state /\
  ptr_dalloca_ghost_vars a.po_prov a.po_taint.t_var a.po_state
    at.po_prov at.po_taint.t_var at.po_state /\
  (!v b sz. FLOOKUP at.po_prov v = SOME (b,sz) ==> dyn_floor C vs <= b) /\
  (!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) /\ dyn_floor C vs <= b /\ 0 < sz ==>
    FLOOKUP at.po_prov v = SOME (b,sz)) /\
  (!v site. FLOOKUP at.po_prov v = SOME site ==> FLOOKUP TG v = NONE) /\
  (!v site. FLOOKUP TG v = NONE /\ FLOOKUP a.po_prov v = SOME site ==>
    FLOOKUP at.po_prov v = SOME site) ==>
  access_ok bound at.po_prov at.po_fn a.po_inst at.po_state
Proof
  assume_tac concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `lo <= bound` by
    (imp_res_tac o1_ctx_shape_implies_o2 >>
      drule_all concretize_stage_entry_reserved_block_end >> strip_tac >> gvs[]) >>
  `!ops tok aid b sz p.
     (mem_read_ops a.po_inst = SOME ops \/ mem_write_ops a.po_inst = SOME ops) /\
     op_prov TG ops.iao_ofst = SOME (tok,aid) /\
     FLOOKUP births (tok,aid) = SOME (b,sz) /\
     FLOOKUP positions (Allocation aid) = SOME (p,sz) ==>
     p + sz <= bound /\ p + sz < dimword(:256)` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `?v. ops.iao_ofst = Var v /\ FLOOKUP TG v = SOME (tok,aid)` by
        (Cases_on `ops.iao_ofst` >> fs[op_prov_def]) >>
     `FLOOKUP a.po_prov v = SOME (b,sz)` by
       (qpat_assum `ptr_ledger_erases _ _ _ _`
          (mp_tac o Q.SPEC `v` o CONJUNCT1 o REWRITE_RULE[ptr_ledger_erases_def]) >>
        simp[ptr_owner_erases_def]) >>
     conj_tac >- (drule_all concretize_stage_tagged_block_end >> strip_tac >> gvs[]) >>
     imp_res_tac o1_ctx_shape_implies_o2 >>
     drule_all ptr_stage_placements_strict_bound >> simp[]) >>
  `MEM a.po_fn C.ctx_functions` by
    (fs[concretizePtrChronologicalHistoryTheory.ptr_observation_reachable_def] >>
     metis_tac[ptrSafeRunTheory.frame_reachable_functions_member]) >>
  `o2_label_positions_ok a.po_inst` by
    (irule inst_shape_ok_o2_label_positions_ok >>
     fs[o1_ctx_shape_def, o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def, listTheory.EVERY_MEM] >>
     metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `a.po_fn`, `ft` |-> `at.po_fn`,
    `inst` |-> `a.po_inst`, `G` |-> `a.po_prov`, `Gout` |-> `at.po_prov`,
    `tn` |-> `a.po_taint`, `tnt` |-> `at.po_taint`, `s` |-> `a.po_state`,
    `t` |-> `at.po_state`, `dyn` |-> `dyn_floor C vs`, `eom` |-> `bound`]
    ptr_dalloca_access_cases) >>
  (impl_tac >- (rpt conj_tac >> asm_rewrite_tac[])) >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `a.po_fn`, `ft` |-> `at.po_fn`,
    `inst` |-> `a.po_inst`, `G` |-> `a.po_prov`, `Gout` |-> `at.po_prov`,
    `tn` |-> `a.po_taint`, `tnt` |-> `at.po_taint`, `s` |-> `a.po_state`,
    `t` |-> `at.po_state`, `dyn` |-> `dyn_floor C vs`, `eom` |-> `bound`]
    ptr_dalloca_access_transport_positive) >>
  (impl_tac >- (rpt conj_tac >> asm_rewrite_tac[])) >> disch_then ACCEPT_TAC
QED
