(* Backward SSA availability for the static roots of forwarding events. *)
Theory readonlyInvokeCopyFwdProtectionOrigin
Ancestors
  ssaAvailablePred internalReturnCopyFwdPlan list venomInst
  readonlyInvokeCopyFwdOccurrenceAlias readonlyInvokeCopyFwdProtection
  invokeCopyFwdCommonDefs readonlyInvokeCopyFwdDefs finite_map words
  venomWfProps venomExecSemantics readonlyInvokeCopyFwdPlan
  o1LowerDloadOccurrence internalReturnCopyFwdAlias venomInstProps venomExecProofs
  ptrDiscipline venomState arithmetic invokeCopyFwdTransport pred_set option

Theorem ircf_alias_boundary_available_root:
  !fn root v. ircf_alias fn root v ==>
  !bb n. wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
    MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
    n <= LENGTH bb.bb_instructions /\
    (!P. boundary_pred fn bb n P ==> P v) ==>
    (!P. boundary_pred fn bb n P ==> P root)
Proof
  ho_match_mp_tac ircf_alias_ind >> conj_tac
  >- simp[] >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `!P. boundary_pred fn bb n P ==> P v` by
    (`inst.inst_opcode <> PHI /\ MEM v' inst.inst_outputs` by
       (qpat_assum `inst.inst_opcode = _` (fn th => rewrite_tac[th]) >>
        qpat_assum `inst.inst_outputs = _` (fn th => rewrite_tac[th]) >>
        simp[NoAsms]) >>
     metis_tac[boundary_pred_definition_input_available]) >>
  metis_tac[]
QED

Theorem ricf_source_alloca_witnesses:
  MEM bb fn.fn_blocks /\ fn_inst_wf fn /\
  ricf_full_alloca_copies fn /\ ricf_src_alloca fn /\
  k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode = MCOPY /\
  (EL k bb.bb_instructions).inst_operands = [Var dst;src;szop] /\
  icf_assign_root (icf_multi_defined_vars fn)
    (dfg_build_function fn) {} dst = SOME dr /\
  IS_SOME (icf_assign_root_op (icf_multi_defined_vars fn)
    (dfg_build_function fn) src) /\
  dfg_get_def (dfg_build_function fn) dr = SOME di /\
  icf_is_alloca di ==>
  ?sv sz da sa.
    src = Var sv /\ szop = Lit sz /\
    MEM da (fn_insts fn) /\ da.inst_opcode = ALLOCA /\
    da.inst_outputs = [dr] /\
    da.inst_operands = [Lit sz] /\
    MEM sa (fn_insts fn) /\ sa.inst_opcode = ALLOCA /\
    sa.inst_outputs = [sv] /\ sa.inst_operands = [Lit sz] /\
    ircf_alias fn dr dst /\
    icf_assign_root (icf_multi_defined_vars fn) (dfg_build_function fn) {} sv = SOME sv
Proof
  strip_tac >>
  `MEM (EL k bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  `?sv si. src = Var sv /\
    dfg_get_def (dfg_build_function fn) sv = SOME si /\ icf_is_alloca si` by
    (fs[ricf_src_alloca_def] >> metis_tac[]) >>
  `?z. szop = Lit z /\ icf_matches_alloca_size di z` by
    (fs[ricf_full_alloca_copies_def] >> metis_tac[]) >> gvs[] >>
  `icf_assign_root (icf_multi_defined_vars fn) (dfg_build_function fn) {} sv = SOME sv` by
    (qpat_x_assum `IS_SOME (icf_assign_root_op _ _ _)` mp_tac >>
     fs[icf_is_alloca_def, icf_assign_root_op_def] >>
     once_rewrite_tac[icf_assign_root_observation] >>
     Cases_on `sv IN icf_multi_defined_vars fn` >>
     simp[icf_assign_predecessor_def]) >>
  `icf_matches_alloca_size si z` by
    (fs[ricf_full_alloca_copies_def] >>
     qpat_x_assum `!bb copy_inst dst src_op size_op. _`
       (qspecl_then [`bb`,`EL k bb.bb_instructions`,`dst`,`Var sv`,`Lit z`] mp_tac) >>
     simp[icf_assign_root_op_def] >> metis_tac[]) >>
  `ircf_alloca_of fn dr z /\ ircf_alloca_of fn sv z` by metis_tac[ircf_alloca_of_dfg] >>
  fs[ircf_alloca_of_def] >> metis_tac[ircf_assign_root_alias]
QED

(* Static witnesses are extracted only against the DFG of this exact function. *)
Theorem ricf_event_alloca_witnesses:
  ricf_event_ok e bb /\ e.rfe_ctx.icf_dfg = dfg_build_function fn /\
  icf_multi_defined_vars fn SUBSET e.rfe_ctx.icf_multi_defined /\
  MEM bb fn.fn_blocks /\ fn_inst_wf fn /\
  ricf_full_alloca_copies fn /\ ricf_src_alloca fn ==>
  ?dst sv dr sr sz da sa.
    (ricf_event_copy e bb).inst_operands = [Var dst;Var sv;Lit sz] /\
    ricf_event_roots e bb = SOME (dr,Var sr,Lit sz) /\
    MEM da (fn_insts fn) /\ da.inst_opcode = ALLOCA /\
    da.inst_outputs = [dr] /\ da.inst_operands = [Lit sz] /\
    MEM sa (fn_insts fn) /\ sa.inst_opcode = ALLOCA /\
    sa.inst_outputs = [sr] /\ sa.inst_operands = [Lit sz] /\
    ircf_alias fn dr dst /\ ircf_alias fn sr sv
Proof
  strip_tac >> drule ricf_event_copy_shape >> strip_tac >>
  drule_all ricf_event_root_checks >> strip_tac >>
  `icf_assign_root (icf_multi_defined_vars fn)
     (dfg_build_function fn) {} dst = SOME d /\
   icf_assign_root_op (icf_multi_defined_vars fn)
     (dfg_build_function fn) src = SOME s` by
    metis_tac[icf_assign_root_some_subset, icf_assign_root_op_some_subset] >>
  `?sv z da sa.
    src = Var sv /\ sz = Lit z /\
    MEM da (fn_insts fn) /\ da.inst_opcode = ALLOCA /\
    da.inst_outputs = [d] /\ da.inst_operands = [Lit z] /\
    MEM sa (fn_insts fn) /\ sa.inst_opcode = ALLOCA /\
    sa.inst_outputs = [sv] /\ sa.inst_operands = [Lit z] /\
    ircf_alias fn d dst /\
    icf_assign_root (icf_multi_defined_vars fn) (dfg_build_function fn) {} sv =
      SOME sv` by
    (irule ricf_source_alloca_witnesses >> simp[] >> conj_tac
     >- (qexists_tac `di` >> metis_tac[]) >>
     qexistsl_tac [`bb`,`e.rfe_index`] >> gvs[ricf_event_copy_def]) >>
  gvs[icf_assign_root_op_def, ircf_alias_refl] >> metis_tac[]
QED

(* Execution payload deliberately has no validation or analysis-context field. *)
Definition ricf_source_copy_payload_def:
  ricf_source_copy_payload vs C p stk PG G tn inst dr sr szop <=>
    p.rpe_block.bb_label = p.rpe_before.vs_current_bb /\
    FST p.rpe_dst = p.rpe_owner /\ FST p.rpe_src = p.rpe_owner /\
    ?n U B HP H dst src.
      inst.inst_operands = [Var dst;src;szop] /\
      occ_frame_reachable vs C stk PG G tn p.rpe_fn inst p.rpe_before
        n p.rpe_owner U B HP H /\
      op_prov H (Var dst) = SOME p.rpe_dst /\
      op_prov H src = SOME p.rpe_src /\
      op_prov H (Var dr) = SOME p.rpe_dst /\
      op_prov H sr = SOME p.rpe_src /\
      FLOOKUP B p.rpe_dst = SOME (p.rpe_db,p.rpe_size) /\
      FLOOKUP B p.rpe_src = SOME (p.rpe_sb,p.rpe_size) /\
      eval_operands inst.inst_operands p.rpe_before =
        SOME [n2w p.rpe_db;n2w p.rpe_sb;n2w p.rpe_size] /\
      p.rpe_before.vs_inst_idx = p.rpe_event.rfe_index /\
      ?fuel. step_inst fuel C inst p.rpe_before = OK p.rpe_after
End

Theorem ricf_source_copy_payload_origin:
  ricf_source_copy_payload vs C p stk PG G tn
    (ricf_event_copy p.rpe_event p.rpe_block) dr sr szop /\
  ricf_event_ok p.rpe_event p.rpe_block /\
  ricf_event_roots p.rpe_event p.rpe_block = SOME (dr,sr,szop) ==>
  ricf_protection_origin vs C p stk PG G tn
Proof
  simp[ricf_source_copy_payload_def, ricf_protection_origin_def] >>
  metis_tac[]
QED

Theorem ricf_actual_source_copy_payload:
  EVERY wf_ssa C.ctx_functions /\ EVERY wf_function C.ctx_functions /\
  EVERY fn_inst_wf C.ctx_functions /\
  vs.vs_allocas = FEMPTY /\ ~ctx_has_dalloca C /\
  occ_frame_reachable vs C stk PG G tn fn (ricf_event_copy e bb) s n a U B HP H /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx = e.rfe_index /\
  e.rfe_index < LENGTH bb.bb_instructions /\
  (ricf_event_copy e bb).inst_opcode = MCOPY /\
  (ricf_event_copy e bb).inst_operands = [Var dst;Var sv;Lit sz] /\
  MEM da (fn_insts fn) /\ da.inst_opcode = ALLOCA /\
  da.inst_outputs = [dr] /\ da.inst_operands = [Lit sz] /\
  MEM sa (fn_insts fn) /\ sa.inst_opcode = ALLOCA /\
  sa.inst_outputs = [sr] /\ sa.inst_operands = [Lit sz] /\
  ircf_alias fn dr dst /\ ircf_alias fn sr sv /\
  step_inst fuel C (ricf_event_copy e bb) s = OK t ==>
  ?p. p.rpe_event = e /\ p.rpe_block = bb /\ p.rpe_fn = fn /\
    p.rpe_before = s /\ p.rpe_after = t /\ p.rpe_owner = a /\
    ricf_source_copy_payload vs C p stk PG G tn
      (ricf_event_copy e bb) dr (Var sr) (Lit sz)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  drule occurrence_alias_reachable >> simp[] >> strip_tac >>
  `frame_reachable F vs C stk PG G tn fn (ricf_event_copy e bb) s` by
    metis_tac[occ_frame_reachable_projection] >>
  `ircf_alias_site_value fn s G dst /\ ircf_alias_site_value fn s G sv` by
    (conj_tac >> irule ircf_alias_reachable_operand >>
     goal_assum (drule_at Any) >> simp[]) >>
  `?db. lookup_var dst s = SOME (n2w db) /\
    FLOOKUP s.vs_allocas da.inst_id = SOME (db,w2n sz)` by
    metis_tac[ircf_alias_site_value_def] >>
  `?sb. lookup_var sv s = SOME (n2w sb) /\
    FLOOKUP s.vs_allocas sa.inst_id = SOME (sb,w2n sz)` by
    metis_tac[ircf_alias_site_value_def] >>
  `FLOOKUP H dst = SOME (a,da.inst_id) /\
   FLOOKUP H sv = SOME (a,sa.inst_id)` by
    (`MEM (Var dst) (ricf_event_copy e bb).inst_operands /\
      MEM (Var sv) (ricf_event_copy e bb).inst_operands` by simp[] >>
     `(ricf_event_copy e bb).inst_opcode <> PHI` by simp[] >>
     metis_tac[occurrence_alias_reachable_operand]) >>
  `(!P. boundary_pred fn bb s.vs_inst_idx P ==> P dst) /\
   (!P. boundary_pred fn bb s.vs_inst_idx P ==> P sv)` by
    (conj_tac >> rpt strip_tac >> irule boundary_pred_operand >>
     goal_assum (drule_at Any) >>
     simp[GSYM ricf_event_copy_def] >> metis_tac[]) >>
  `fn_reachable fn bb.bb_label` by
    (qpat_assum `bb.bb_label = s.vs_current_bb` (pure_rewrite_tac o single) >>
     qpat_assum `occurrence_alias_boundary fn s a H`
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [occurrence_alias_boundary_def])) >>
  `(!P. boundary_pred fn bb s.vs_inst_idx P ==> P dr) /\
   (!P. boundary_pred fn bb s.vs_inst_idx P ==> P sr)` by
    metis_tac[ircf_alias_boundary_available_root, LESS_IMP_LESS_OR_EQ] >>
  `FLOOKUP H dr = SOME (a,da.inst_id) /\
   FLOOKUP H sr = SOME (a,sa.inst_id)` by
    metis_tac[occurrence_alias_reachable_available, ircf_alias_refl] >>
  `FLOOKUP B (a,da.inst_id) = SOME (db,w2n sz) /\
   FLOOKUP B (a,sa.inst_id) = SOME (sb,w2n sz)` by
    metis_tac[occ_frame_reachable_annotation_static, occurrence_annotation_ok_def,
              occurrence_allocas_ok_def] >>
  rpt (qpat_x_assum `!P. boundary_pred _ _ _ P ==> _` kall_tac) >>
  qexists_tac `<| rpe_event := e; rpe_block := bb; rpe_fn := fn;
    rpe_before := s; rpe_after := t; rpe_owner := a;
    rpe_dst := (a,da.inst_id); rpe_src := (a,sa.inst_id);
    rpe_db := db; rpe_sb := sb; rpe_size := w2n sz |>` >>
  simp[ricf_source_copy_payload_def] >>
  qexistsl_tac [`n`,`U`,`B`,`HP`,`H`] >>
  simp[op_prov_def, eval_operands_def, eval_operand_def] >> metis_tac[]
QED

Theorem ricf_actual_copy_origin:
  EVERY wf_ssa C.ctx_functions /\ EVERY wf_function C.ctx_functions /\
  EVERY fn_inst_wf C.ctx_functions /\
  vs.vs_allocas = FEMPTY /\ ~ctx_has_dalloca C /\
  ricf_full_alloca_copies fn /\ ricf_src_alloca fn /\
  occ_frame_reachable vs C stk PG G tn fn (ricf_event_copy e bb) s n a U B HP H /\
  ricf_event_ok e bb /\ e.rfe_ctx.icf_dfg = dfg_build_function fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx = e.rfe_index /\
  step_inst fuel C (ricf_event_copy e bb) s = OK t ==>
  ?p. p.rpe_event = e /\ p.rpe_block = bb /\ p.rpe_fn = fn /\
    p.rpe_before = s /\ p.rpe_after = t /\ p.rpe_owner = a /\
    ricf_protection_origin vs C p stk PG G tn
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule occurrence_alias_reachable >> simp[] >> strip_tac >>
  `icf_multi_defined_vars fn SUBSET e.rfe_ctx.icf_multi_defined` by
    (`ssa_form fn` by metis_tac[EVERY_MEM, venomWfTheory.wf_ssa_def] >>
     simp[icf_multi_defined_vars_ssa]) >>
  drule_all ricf_event_alloca_witnesses >> strip_tac >>
  `e.rfe_index < LENGTH bb.bb_instructions /\
   (ricf_event_copy e bb).inst_opcode = MCOPY` by
    metis_tac[ricf_event_copy_shape] >>
  drule_all ricf_actual_source_copy_payload >> strip_tac >>
  qexists_tac `p` >> simp[] >>
  irule ricf_source_copy_payload_origin >> metis_tac[]
QED
