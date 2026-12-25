Theory functionInlinerOutputPrune
Ancestors
  o2FunctionInlinerContract functionInlinerContract o2PtrRow o2PtrRunDriver
  o1PipelineCompose o1ComposeSupport o1FnScheduleDecompHelpers
  ptrDiscipline ptrDisciplineAgree ctxLookupAgree fcgPruning fcgDefs
  venomWf list

Triviality inliner_o2_prune_shape:
  inliner_shape_ok_at ShapeO2 unit.cu_context /\
  reachable_ctx (prune_unit_fcg_unreachable unit fcg).cu_context =
    reachable_ctx unit.cu_context ==>
  inliner_shape_ok_at ShapeO2 (prune_unit_fcg_unreachable unit fcg).cu_context
Proof
  simp[inliner_shape_ok_at_def, LET_THM] >>
  strip_tac >> asm_rewrite_tac[] >> rpt conj_tac
  >- (fs[o1FnScheduleDecompHelpersTheory.ctx_inst_ids_distinct_ir_ids,
         fcgDefsTheory.prune_unit_fcg_unreachable_def] >>
      irule o1ComposeSupportTheory.namespace_filter_distinct >> simp[])
  >- (irule o1_prune_every >> simp[])
  >> simp[fcgPruningTheory.prune_fcg_unreachable_names, FILTER_ALL_DISTINCT]
QED

Triviality inliner_prune_ptr_discipline:
  ctx_agree (fcg_is_reachable fcg) unit.cu_context
    (prune_unit_fcg_unreachable unit fcg).cu_context /\
  (!entry. unit.cu_context.ctx_entry = SOME entry ==> fcg_is_reachable fcg entry) /\
  ptr_discipline_of F Q lo unit.cu_context vs ==>
  ptr_discipline_of F Q lo (prune_unit_fcg_unreachable unit fcg).cu_context vs
Proof
  simp[ptr_discipline_of_run_ok, o2PtrRunDriverTheory.ptr_run_ok_def] >>
  strip_tac >> asm_rewrite_tac[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all_then (assume_tac o CONJUNCT1)
        (SIMP_RULE bool_ss [fcgPruningTheory.prune_unit_fcg_unreachable_fields]
          (Q.INST [`ctx` |-> `unit.cu_context`,
                   `ctx'` |-> `(prune_unit_fcg_unreachable unit fcg).cu_context`]
            frame_reachable_while_ctx_agree_back)) >>
      first_x_assum drule >> strip_tac >> asm_rewrite_tac[] >>
      fs[ctx_has_dalloca_def, EXISTS_MEM,
           fcgPruningTheory.MEM_prune_unit_fcg_unreachable_functions] >> metis_tac[])
  >> qexists_tac `P` >> irule o1_prune_every >> simp[]
QED

Theorem o2_inliner_stage_inv_prune_F:
  !unit fcg D vs.
    fcg = fcg_analyze unit.cu_context /\
    ctx_wf (reachable_ctx unit.cu_context) /\
    wf_invoke_targets (reachable_ctx unit.cu_context) /\
    inliner_stage_inv_with_taint_at F ShapeO2 D unit.cu_context vs ==>
    inliner_stage_inv_with_taint_at F ShapeO2 D (prune_unit_fcg_unreachable unit fcg).cu_context vs
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `pruned = (prune_unit_fcg_unreachable unit fcg).cu_context` >>
  `pruned = reachable_ctx unit.cu_context` by
    simp[Abbr `pruned`, functionInlinerContractTheory.reachable_ctx_def,
         fcgDefsTheory.prune_unit_fcg_unreachable_def] >>
  `wf_invoke_targets pruned /\ ctx_has_entry pruned` by
    fs[venomWfTheory.ctx_wf_def] >>
  `fcg_analyze pruned = fcg` by
    (unabbrev_all_tac >> irule fcgPruningTheory.fcg_analyze_prune_reachable_wf >> simp[]) >>
  `FILTER (\fn. fcg_is_reachable fcg fn.fn_name) pruned.ctx_functions =
    pruned.ctx_functions` by
    simp[FILTER_EQ_ID, EVERY_MEM, Abbr `pruned`,
         fcgPruningTheory.MEM_prune_unit_fcg_unreachable_functions] >>
  `reachable_ctx pruned = reachable_ctx unit.cu_context` by
    (qpat_assum `pruned = reachable_ctx _` (ONCE_REWRITE_TAC o single o SYM) >>
     PURE_REWRITE_TAC [functionInlinerContractTheory.reachable_ctx_def] >>
     qpat_assum `fcg_analyze pruned = fcg` (ONCE_REWRITE_TAC o single) >>
     qpat_assum `FILTER _ pruned.ctx_functions = _` (ONCE_REWRITE_TAC o single) >>
     simp[]) >>
  `ctx_agree (fcg_is_reachable fcg) unit.cu_context pruned` by
    (unabbrev_all_tac >> irule prune_unit_ctx_agree_reachable_wf >> first_assum ACCEPT_TAC) >>
  `!entry. unit.cu_context.ctx_entry = SOME entry ==> fcg_is_reachable fcg entry` by
    (qpat_x_assum `ctx_has_entry pruned` mp_tac >>
     simp[Abbr `pruned`, venomWfTheory.ctx_has_entry_def, venomInstTheory.ctx_fn_names_def,
          fcgPruningTheory.prune_unit_fcg_unreachable_fields,
          fcgPruningTheory.prune_fcg_unreachable_names, MEM_FILTER] >> rpt strip_tac >> gvs[]) >>
  `pruned.ctx_entry = unit.cu_context.ctx_entry /\
    pruned.ctx_global_reserved = unit.cu_context.ctx_global_reserved` by
    simp[Abbr `pruned`, fcgPruningTheory.prune_unit_fcg_unreachable_fields] >>
  `!M. (!fn i s. M unit.cu_context fn i s ==> M pruned fn i s) /\
        mem_inv M unit.cu_context vs ==> mem_inv M pruned vs` by
    (rpt strip_tac >> irule mem_inv_ctx_agree >>
     qexistsl_tac [`fcg_is_reachable fcg`, `unit.cu_context`] >> simp[]) >>
  qpat_x_assum `inliner_stage_inv_with_taint_at _ _ _ _ _`
    (CONJUNCTS_THEN2 assume_tac
       (CONJUNCTS_THEN2 assume_tac (qx_choosel_then [`ptrmap`,`writemap`] strip_assume_tac)) o
     PURE_REWRITE_RULE [inliner_stage_inv_with_taint_at_def]) >>
  PURE_REWRITE_TAC [inliner_stage_inv_with_taint_at_def] >>
  rpt conj_tac
  >- (unabbrev_all_tac >> irule inliner_o2_prune_shape >>
      rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (qpat_x_assum `src_inv_of F o2_ptr_ok D _ vs`
        (strip_assume_tac o PURE_REWRITE_RULE [src_inv_of_def]) >>
      PURE_REWRITE_TAC [src_inv_of_def] >> rpt conj_tac
      >- (qpat_assum `pruned.ctx_global_reserved = _` (ONCE_REWRITE_TAC o single) >>
          first_assum ACCEPT_TAC)
      >- metis_tac[raw_mem_ok_ctx_free]
      >- (unabbrev_all_tac >> irule o1_prune_every >> first_assum ACCEPT_TAC)
      >- (qexists_tac `lo` >> conj_tac
          >- (PURE_REWRITE_TAC [fixed_region_reserved_def] >>
              qpat_assum `pruned.ctx_global_reserved = _` (ONCE_REWRITE_TAC o single) >>
              fs[fixed_region_reserved_def]) >>
          unabbrev_all_tac >> irule inliner_prune_ptr_discipline >>
          rpt conj_tac >> first_assum ACCEPT_TAC)
      >- (irule taint_within_ctx_agree >>
          qexistsl_tac [`fcg_is_reachable fcg`, `unit.cu_context`] >>
          rpt conj_tac >> first_assum ACCEPT_TAC)
      >- (unabbrev_all_tac >> irule fmp_free_ctx_prune >> first_assum ACCEPT_TAC)
      >- metis_tac[dload_offset_ok_ctx_free]
      >> unabbrev_all_tac >> first_x_assum irule >> simp[dload_headroom_ok_prune])
  >> qexistsl_tac [`ptrmap`, `writemap`] >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (unabbrev_all_tac >> irule o1_prune_every >> first_assum ACCEPT_TAC)
  >> qpat_assum `reachable_ctx pruned = _` (ONCE_REWRITE_TAC o single) >>
  first_assum ACCEPT_TAC
QED
