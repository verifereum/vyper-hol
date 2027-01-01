(*
 * ConcretizeMemLoc (stage 2), static stage: the output state's headroom
 * (fmp_variant_room NONE) puts the DALLOCA region above the layout end.
 *)
Theory o1ContractConcretize
Ancestors
  o2ConcretizeSharedPilotScratch[qualified]
  o1PassContract venomPassSchedule venomCompilerTypes ptrDiscipline
  ptrStaticDiscipline concretizeStepContract concretizeStageSim
  concretizeStageStatic concretizeStageFramePtr concretizeStageTaint
  concretizeStageShape concretizeStageBlockEnd
  concretizeStageRequests o1LowerDloadClosure

Theorem o1_static_stage_concretize_mem_loc_headroom:
  !C C' vs.
    ctx_pass_stage rpolicy (EL 2 o1_fn_passes)
      (o1_walk_view rpolicy 2) C C' /\
    o1_pre 2 C C' /\ dead_wf D /\ o1_ctx_shape C /\
    o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ o1_inv D 2 C vs /\
    (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
    (ctx_has_dalloca C ==> fmp_variant_room NONE C' vs) ==>
    ctx_sim_fuel (pass_fuel (EL 2 o1_fn_passes) C') D C C' vs vs /\
    ctx_abort_rq D C C' vs vs /\
    o1_inv D (SUC 2) C' vs
Proof
  `EL 2 o1_fn_passes = CFP_Simple VP_ConcretizeMemLoc` by EVAL_TAC >>
  rpt strip_tac >>
  imp_res_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  gvs[o1_inv_def, o1_src_inv_def, o1_static_inv_def,
      fmp_variant_room_def] >>
  `ctx_inst_ids_distinct C` by fs[o1_ctx_shape_def] >>
  `EVERY pre_fmp_syntax_ok C.ctx_functions` by
    (fs[o1_pre_def, o1_fn_row_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  `EVERY all_reachable C.ctx_functions /\
   EVERY fn_defs_reach_uses C.ctx_functions` by
    fs[listTheory.EVERY_MEM, make_ssa_input_ok_def] >>
  `EVERY (\fn. EXISTS (\i. i.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn)
       (fn_insts fn) ==> affine_pointer_ops fn (ptr_roots (K {}) fn)) C.ctx_functions` by
    (qpat_assum `ptr_discipline F lo C vs`
       (strip_assume_tac o REWRITE_RULE [ptr_discipline_def]) >>
     simp[listTheory.EVERY_MEM] >> rpt strip_tac >>
     `fn_ptr_ok P fn` by fs[listTheory.EVERY_MEM] >>
     irule affine_pointer_ops_empty_roots >>
     qexists_tac `P` >> fs[fn_ptr_ok_def]) >>
  drule_all concretize_stage_shape >> strip_tac >>
  `EVERY ssa_form C'.ctx_functions` by
    (irule concretize_stage_ssa_form >> metis_tac[]) >>
  `ctx_has_dalloca C ==>
   ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp` by
    metis_tac[] >>
  `ctx_sim_fuel (pass_fuel (CFP_Simple VP_ConcretizeMemLoc) C') D C C' vs vs` by
    (simp[pass_fuel_def] >>
     irule concretize_stage_sim_fuel_headroom_static >> simp[] >> metis_tac[]) >>
  `ctx_abort_rq D C C' vs vs` by
    (irule concretize_stage_abort_rq_headroom_static >> simp[] >> metis_tac[]) >>
  `mem_inv (static_mem_ok eom) C' vs` by
    (irule concretize_stage_static_mem_static >> simp[] >> metis_tac[]) >>
  `?P. EVERY (fn_static_ptr_ok P) C'.ctx_functions` by
    (qpat_assum `ptr_discipline F lo C vs`
       (strip_assume_tac o REWRITE_RULE [ptr_discipline_def]) >>
     qexists_tac `P` >> irule concretize_stage_static_ptr_ok >>
     qexistsl [`C`, `rpolicy`, `o1_walk_view rpolicy 2`] >>
     fs[listTheory.EVERY_MEM] >> rpt strip_tac >>
     irule fn_ptr_ok_static >> res_tac) >>
  `!stk PG G tn fn inst s.
     frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
       vs C' stk PG G tn fn inst s ==>
     ptr_state_ok eom G tn fn inst s \/ decode_stop G tn fn s` by
    (mp_tac concretize_stage_frame_ptr_ok_static >>
     (impl_tac >- (simp[] >> metis_tac[])) >> simp[]) >>
  `taint_within F D C' vs` by
    (irule concretize_stage_taint_within_static >> simp[] >> metis_tac[]) >>
  `!entry out.
     C'.ctx_entry = SOME entry /\ lookup_function entry C'.ctx_functions = SOME out ==>
     (!lbl bound. FLOOKUP out.fn_bb_eom lbl = SOME bound ==> bound <= eom) /\
     (!stk PG G tn fn inst s bound.
        frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
          vs C' stk PG G tn fn inst s /\
        FLOOKUP out.fn_bb_eom
          (if stk = [] then s.vs_current_bb else (LAST stk).cf_state.vs_current_bb) =
          SOME bound ==>
        decode_stop G tn fn s \/ access_ok bound G fn inst s)` by
    (rpt strip_tac
     >- (irule (PURE_REWRITE_RULE
       [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
       (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] concretize_stage_block_end_le_max_live)) >> goal_assum (drule_at Any) >>
         simp[] >> metis_tac[])
     >> irule concretize_stage_frame_block_access >> goal_assum (drule_at Any) >>
     simp[] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED
