Theory loadElimCaptureSteps
Ancestors
  loadElimCaptureInvariant loadElimTargetWrites loadElimDefs
  loadElimOccurrence loadElimKeyRead basePtrProofs cfgTransformProofs list rich_list pred_set

Theorem le_latest_captures_step:
  le_latest_captures m ctx cfg result actions h t /\
  (!pa. MEM pa actions ==>
    lookup_var pa.pa_phi_out t' = lookup_var pa.pa_phi_out t) ==>
  le_latest_captures m ctx cfg result actions
    (h ++ [StepOcc bb n fuel u p]) t'
Proof
  strip_tac >>
  `le_latest_captures m ctx cfg result actions h t'` by
    (irule le_latest_captures_lookup_transport >> metis_tac[]) >>
  pop_assum mp_tac >> simp[le_latest_captures_def] >>
  rpt strip_tac >>
  qpat_x_assum `_ ++ [_] = _` mp_tac >>
  once_rewrite_tac[APPEND_EQ_APPEND] >>
  strip_tac >> gvs[APPEND_EQ_CONS] >>
  first_x_assum irule >> simp[] >>
  (conj_tac
   >- (qexistsl [`bb'`, `p'`, `pre`] >> simp[] >> metis_tac[]) >>
   qexistsl [`inst`, `lbl`, `su`, `su'`] >> simp[])
QED

Theorem le_collected_step_capture_frame:
  DISJOINT G (set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  (target = inst \/ ?visit_ctx selected ll.
     target = load_elim_inst visit_ctx selected ll inst) /\
  step_inst fuel run_ctx target t = OK t' ==>
  !pa. MEM pa actions ==>
    lookup_var pa.pa_phi_out t' = lookup_var pa.pa_phi_out t
Proof
  rpt strip_tac >> irule step_inst_preserves_lookup >>
  goal_assum (drule_at Any) >>
  `~MEM pa.pa_phi_out inst.inst_outputs` by
    (strip_tac >>
     `MEM pa.pa_phi_out (fn_all_vars fn)` by metis_tac[inst_output_in_fn_all_vars] >>
     fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  gvs[] >>
  mp_tac (Q.INST [`ctx` |-> `visit_ctx`, `actions` |-> `selected`]
    le_transformed_outputs_subset) >> simp[SUBSET_DEF] >>
  metis_tac[]
QED

Theorem le_latest_captures_transformed_step:
  le_latest_captures m ctx cfg result actions h t /\
  DISJOINT G (set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  (target = inst \/ ?visit_ctx selected ll.
     target = load_elim_inst visit_ctx selected ll inst) /\
  step_inst fuel run_ctx target t = OK t' ==>
  le_latest_captures m ctx cfg result actions
    (h ++ [StepOcc bb n source_fuel u p]) t'
Proof
  strip_tac >> irule le_latest_captures_step >>
  qexists `t` >> simp[] >>
  rpt strip_tac >> irule le_collected_step_capture_frame >> metis_tac[]
QED
