Theory loadElimTraceOccurrences
Ancestors
  loadElimFrameVisits loadElimOccurrence o2DynRootsDefs contextCodegenRel
  venomExecProofs venomInst venomState list rich_list

Definition le_occ_root_step_def:
  le_occ_root_step fn R (StepOcc bb n fuel s t) =
    gen_step (EL n bb.bb_instructions) s R /\
  le_occ_root_step fn R (PhiOcc bb s t) = entry_roots fn t R
End

Definition le_occ_roots_ok_def:
  le_occ_roots_ok P fn R [] = T /\
  le_occ_roots_ok P fn R (e::es) =
    ((case e of
       StepOcc bb n fuel s t => P R (EL n bb.bb_instructions) s
     | PhiOcc bb s t => T) /\
    le_occ_roots_ok P fn (le_occ_root_step fn R e) es)
End

Theorem le_occ_roots_ok_append:
  !es fs R.
    le_occ_roots_ok P fn R (es ++ fs) <=>
    le_occ_roots_ok P fn R es /\
    le_occ_roots_ok P fn (FOLDL (le_occ_root_step fn) R es) fs
Proof
  Induct >> simp[le_occ_roots_ok_def] >> metis_tac[]
QED

Theorem le_frame_visits_active[local]:
  wf_function fn /\ fn_entry_state fn s0 /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\
  j < LENGTH vs /\ EL j vs = (e,fn,i,s) ==>
  active_inst fn i s
Proof
  strip_tac >> drule_all le_frame_visits_execution >> strip_tac >>
  first_x_assum drule >> simp[active_inst_def] >>
  metis_tac[lookup_block_MEM, lookup_block_label]
QED

Theorem le_visit_root_entry[local]:
  enters_block fn s u ==>
  ?bb t. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         eval_phis s bb.bb_instructions = OK t /\
         u = (t with vs_inst_idx := phi_prefix_length bb.bb_instructions) /\
         !R e i. visit_roots R (e,fn,i,u) = entry_roots fn t R
Proof
  rw[enters_block_def] >>
  `s_phi.vs_current_bb = s.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  simp[visit_roots_def, block_entry_visit_def, entry_roots_def] >> metis_tac[]
QED

Theorem le_frame_visits_occurrence:
  wf_function fn /\ fn_entry_state fn s0 /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\
  (!j e i s. j < LENGTH vs /\ EL j vs = (e,fn,i,s) ==> P (roots_at vs j) i s) ==>
  !k e i s. k < LENGTH vs /\ EL k vs = (e,fn,i,s) ==>
  ?es. le_occ_prefix C fn s0 es i s /\
       roots_at vs k = FOLDL (le_occ_root_step fn) empty_roots es /\
       le_occ_roots_ok P fn empty_roots es
Proof
  strip_tac >> drule_all le_frame_visits_execution >> strip_tac >>
  Induct
  >- (rpt gen_tac >> strip_tac >>
      `vs <> []` by (Cases_on `vs` >> gvs[]) >>
      `enters_block fn s0 s` by
        (qpat_x_assum `vs <> [] ==> _` drule >> simp[]) >>
      drule le_visit_root_entry >> strip_tac >>
      `active_inst fn i s` by metis_tac[le_frame_visits_active] >>
      qexists_tac `[PhiOcc bb s0 t]` >>
      qpat_x_assum `s = (_ with vs_inst_idx := _)` SUBST_ALL_TAC >>
      conj_tac >- (irule (cj 1 le_occ_prefix_rules) >> simp[]) >>
      simp[roots_at_def, le_occ_root_step_def, le_occ_roots_ok_def]) >>
  rpt gen_tac >> strip_tac >>
  `k < LENGTH vs` by decide_tac >>
  qpat_x_assum `!j. _ < LENGTH vs ==> _`
    (qspec_then `k` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> rename1 `EL k vs = (prev_e,fn,prev_i,u)` >>
  qpat_x_assum `!e i s. _ ==> ?es. _`
    (qspecl_then [`prev_e`,`prev_i`,`u`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  strip_tac >>
  `P (FOLDL (le_occ_root_step fn) empty_roots es) prev_i u` by metis_tac[] >>
  `FOLDL visit_step empty_roots (TAKE (SUC k) vs) =
   gen_step prev_i u (roots_at vs k)` by
    (ONCE_REWRITE_TAC [roots_at_def] >> simp[TAKE_SUC, FOLDL_APPEND, visit_step_def]) >>
  `active_inst fn i s` by metis_tac[le_frame_visits_active] >>
  qpat_x_assum `SUC k < LENGTH vs ==> _` drule >> strip_tac >> gvs[]
  >- (
    qexists_tac `es ++ [StepOcc bb u.vs_inst_idx k' u t]` >>
    conj_tac >- (irule (cj 2 le_occ_prefix_rules) >> metis_tac[]) >>
    simp[roots_at_def, visit_roots_def, FOLDL_APPEND,
         le_occ_root_step_def, le_occ_roots_ok_append, le_occ_roots_ok_def]) >>
  drule le_visit_root_entry >> strip_tac >>
  qpat_x_assum `s = (_ with vs_inst_idx := _)` SUBST_ALL_TAC >>
  qexists_tac `es ++ [StepOcc bb u.vs_inst_idx k' u t; PhiOcc bb' t t']` >>
  conj_tac >- (irule (cj 3 le_occ_prefix_rules) >> metis_tac[]) >>
  simp[roots_at_def, FOLDL_APPEND, le_occ_root_step_def,
       le_occ_roots_ok_append, le_occ_roots_ok_def]
QED
