Theory o2FmpInvokeMatch
Ancestors
  o2FmpLoweringHandoffDefs fmpStageFmpStepsCallMatch fmpStageFmpStepsInvokePosition
  fmpStageOpBaseActual fmpStageCoverBackFmpArity fmpStageRunnerFacts
  fmpStageFocus fmpStageRel fmpStepLayout fmpLowerDefs fmpAnalysisDefs fmpAnalysisProps
  fmpRestoreEraseShape fmpRestoreEraseProps fmpRestoreErase fmpRestoreErasePlan
  venomExecSemantics venomInst venomWf venomInstIdsProps
  contextActiveInstProps unitShapeDefs venomFnScheduleRunner irSupply
  fcgBridge fcgDefs callLayoutDefs
  list finite_map option cfgWf words venomPassDispatcher
  fmpStageFmpStepsCallArgs fmpStageOpBase livenessProofs ptrDiscipline
  o1LowerDloadRelocationKernel venomWfProps venomExecProofs venomState
  venomInstProps contextCodegenRel fmpLedgerProps fmpLowerSequenceExec rich_list

Theorem fmp_frame_call_lowered_ids:
  fmp_stage_lowered infos ctx runner fn fn' /\ wf_function fn ==>
  ALL_DISTINCT (fn_labels fn') /\ fn_inst_ids_distinct fn'
Proof
  strip_tac >>
  conj_tac >- (drule_all fmp_stage_lowered_shape >> fs[wf_function_def]) >>
  qpat_x_assum `fmp_stage_lowered _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_lowered_def, LET_THM]) >>
  `fmp_lower_function (strip_ctx_dalloca_restores ctx) sp
    (strip_dalloca_restores fn) = SOME (fn',sp')` by
    simp[fmp_lower_function_def] >>
  drule fmp_strip_supply_covers >>
  strip_tac >>
  `fn_inst_ids_distinct (strip_dalloca_restores fn)` by
    metis_tac[fmp_strip_fn_ids_distinct, wf_function_def] >>
  drule fmp_lower_function_ids_distinct >>
  fs[fn_inst_ids_distinct_def, fn_insts_def, MAP_FLAT, MAP_MAP_o,
     ir_supply_covers_fn_def, fn_ir_inst_ids_def, block_ir_inst_ids_def,
     EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF]
QED

Theorem fmp_invoke_targets_member:
  MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) ==>
  MEM nm (fn_invoke_targets fn)
Proof
  simp[fn_invoke_targets_def, fcg_scan_function_def, mem_get_invoke_targets,
       decode_invoke_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem fmp_observed_call_operands[local]:
  fmp_stage_lowered infos observed.cu_context runner fn fn' /\
  wf_function fn /\ fn.fn_fmp_signature = NONE /\
  active_inst fn i s /\ MEM j (fn_insts fn') /\ j.inst_id = i.inst_id /\
  MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
  fmp_lowering_view X' fn observed /\ lookup_function nm X'.ctx_functions = SOME g' /\
  g'.fn_fmp_signature = SOME sig /\ ~sig.fms_publishes ==>
  j.inst_opcode = INVOKE /\ j.inst_outputs = i.inst_outputs /\
  decode_invoke j = SOME (nm,ops ++ if sig.fms_has_fmp_param then [Var runner] else []) /\
  LENGTH ops = LENGTH (fn_user_param_insts g')
Proof
  strip_tac >>
  drule_all fmp_frame_call_lowered_ids >> strip_tac >>
  drule_all fmp_invoke_targets_member >> strip_tac >>
  `?seen. lookup_function nm observed.cu_context.ctx_functions = SOME seen /\
     seen.fn_fmp_signature = SOME sig /\
     LENGTH (fn_user_param_insts seen) = LENGTH (fn_user_param_insts g')` by
    (fs[fmp_lowering_view_def] >> first_x_assum drule_all >> simp[] >> metis_tac[]) >>
  drule_all call_witness_target >> disch_then assume_tac >>
  `LENGTH ops = LENGTH (fn_user_param_insts g')` by
    (qpat_x_assum `fmp_stage_lowered _ _ _ _ _`
      (strip_assume_tac o SRULE [fmp_stage_lowered_def, LET_THM]) >>
     `(strip_dalloca_restores fn).fn_fmp_signature = NONE /\
        MEM i (fn_insts (strip_dalloca_restores fn)) /\ i.inst_operands = Label nm::ops` by
       fs[strip_dalloca_restores_def, strip_dalloca_restores_insts, MEM_FILTER,
          decode_invoke_def, AllCaseEqs()] >>
     drule_all fmp_lower_invoke_user_arity >> strip_tac >>
     gvs[strip_ctx_dalloca_restores_def, lookup_function_map]) >>
  `j.inst_opcode = INVOKE /\ j.inst_outputs = i.inst_outputs` by
    (qpat_x_assum `_ \/ _` strip_assume_tac >> simp[] >>
     drule_all fmp_lower_invoke_inst >> strip_tac >>
     drule fmp_resolve_invoke_some >> strip_tac >>
     gvs[decode_invoke_def, strip_ctx_dalloca_restores_def, lookup_function_map,
         strip_dalloca_restores_def, fmp_info_of_signature_def]) >>
  simp[] >>
  qpat_assum `fmp_stage_lowered _ _ _ _ _`
    (mp_then (Pos hd) (qspecl_then [`ops`, `nm`, `j`, `i`] mp_tac)
       call_witness_decode) >>
  simp[] >> strip_tac >> gvs[]
QED

Theorem fmp_focus_call_match:
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t /\
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE /\
  pre_fmp_syntax_ok fn /\ active_inst fn i s /\ active_inst fn' j t /\
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
  out.fpo_function = fn' /\ fmp_lowering_view X' fn observed /\
  fmp_stretch_callees Del X X' vs' fmp eom fn /\
  lookup_function nm X.ctx_functions = SOME g ==>
  ?g' sig extra.
    lookup_function nm X'.ctx_functions = SOME g' /\
    fmp_callee_summary Del X X' vs' fmp eom g g' /\
    g'.fn_fmp_signature = SOME sig /\ ~sig.fms_publishes /\
    j.inst_opcode = INVOKE /\ j.inst_outputs = i.inst_outputs /\
    decode_invoke j = SOME (nm,ops ++ extra) /\
    LENGTH ops = LENGTH (fn_user_param_insts g) /\
    ((extra = [] /\ ~sig.fms_has_fmp_param) \/
     (?runvar. extra = [Var runvar] /\ lookup_var runvar t = SOME (n2w lo) /\
        sig.fms_has_fmp_param))
Proof
  strip_tac >>
  drule_all fmp_actual_step_witness >> strip_tac >> gvs[] >>
  drule_all fmp_frame_call_lowered_ids >> strip_tac >>
  drule_all call_frame_witness >> strip_tac >>
  `MEM i (fn_insts fn) /\ MEM j (fn_insts out.fpo_function)` by
    metis_tac[active_inst_mem_fn_insts] >>
  drule_all fmp_invoke_targets_member >> strip_tac >>
  qpat_assum `fmp_stretch_callees _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stretch_callees_def]) >>
  first_x_assum drule_all >> strip_tac >>
  qpat_assum `fmp_callee_summary _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_callee_summary_def]) >>
  drule_all fmp_observed_call_operands >> strip_tac >>
  qpat_assum `fmp_stage_lowered _ ctx _ fn out.fpo_function`
    (mp_then (Pos hd) (qspecl_then [`ops`, `nm`, `j`, `i`] mp_tac)
       call_witness_decode) >>
  impl_tac >- (simp[] >> metis_tac[call_witness_target]) >>
  strip_tac >>
  rename1 `FLOOKUP infos1 nm = SOME (fmp_info_of_signature sig1)` >>
  `sig1.fms_has_fmp_param = sig.fms_has_fmp_param` by
    (irule call_decode_decision >> metis_tac[]) >>
  Cases_on `sig.fms_has_fmp_param` >>
  gvs[] >>
  drule_all call_consumes_runner >> strip_tac >>
  simp[]
QED

Theorem fmp_invoke_frontier_cut:
  fmp_stage_frontier infos fn erased env live sm seed frame_base lo regions raw /\
  fmp_ledger_ok (fn_insts fn) env t lo regions /\
  fmp_ledger_link sm frame_base lo regions /\
  fmp_sites_ok sm floor raw0 lo raw /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < frame_base ==> c + z <= elo) /\
  EVERY (\r. elo <= r.fr_lo) regions /\ elo <= lo ==>
  ?cut. elo <= cut /\ cut <= lo /\ fmp_frontier_rel seed frame_base cut raw /\
    fmp_sites_ok sm floor raw0 cut raw
Proof
  simp[fmp_stage_frontier_def] >> strip_tac
  >- (qexists_tac `lo` >> simp[]) >>
  rename1 `fmp_frontier_rel seed frame_base r.fr_lo raw` >>
  qexists_tac `r.fr_lo` >>
  gvs[fmp_ledger_ok_def] >>
  qpat_x_assum `fmp_sites_ok _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_sites_ok_def]) >>
  PURE_REWRITE_TAC [fmp_sites_ok_def] >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >>
  qpat_assum `!b z c id. _ ==> 0 < z /\ _` drule >>
  strip_tac >> simp[] >>
  Cases_on `b < frame_base`
  >- (qpat_assum `!b z c id. _ /\ b < frame_base ==> _` drule >>
      simp[] >> decide_tac) >>
  `c < r.fr_hi` by decide_tac >>
  qpat_x_assum `fmp_ledger_link _ _ _ _` mp_tac >>
  simp[fmp_ledger_link_def] >>
  disch_then (qspecl_then [`b`, `z`, `c`, `id`] mp_tac) >> simp[] >>
  strip_tac >>
  `(LAST (r::rs)).fr_lo <= r.fr_lo` by
    (Cases_on `rs = []` >- simp[] >>
     drule fmp_ledger_bounds >>
     disch_then (qspec_then `LAST rs` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[LAST_DEF, MEM_LAST_NOT_NIL] >> decide_tac) >>
  Cases_on `(LAST (r::rs)).fr_lo <= c` >> gvs[]
  >>~- ([`MEM (r0:fmp_region) rs`],
      drule fmp_ledger_bounds >>
      disch_then (qspec_then `r0` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
      simp[]) >>
  decide_tac
QED
