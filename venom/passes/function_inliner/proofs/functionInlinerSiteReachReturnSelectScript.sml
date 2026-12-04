Theory functionInlinerSiteReachReturnSelect
Ancestors
  functionInlinerSiteReachCalls functionInlinerSiteReachSync
  functionInlinerSiteRun functionInlinerSiteGuard functionInlinerSiteRel
  o1LowerDloadOccurrence ptrDisciplineCallCtx o1LowerDloadJointRelation
  finite_map pred_set list arithmetic venomExecSemantics venomState

(* Select the physical caller from the snapshot, retaining the fresh-name
   counter but rolling back both the owner-scoped sites and the dynamic map. *)
Definition inl_reach_return_witness_def:
  inl_reach_return_witness w cf sp ti tp ofr U f fs a suspended dyn =
    let f' = inl_reach_return_frame f cf.cf_inst.inst_outputs (next_inst sp) in
    w with <|rw_owner := ofr.of_owner; rw_occ_stack := U;
      rw_births := DRESTRICT w.rw_births {id | FST id <> w.rw_owner};
      rw_occ_params := ofr.of_params; rw_occ := f'.if_occ;
      rw_frame := f'; rw_coframes := fs;
      rw_activation := a with <|ia_inst := ti; ia_state := next_inst tp|>;
      rw_suspended := suspended;
      rw_sites := DRESTRICT w.rw_sites {id | FST id <> w.rw_owner};
      rw_dyn := dyn|>
End

Theorem inl_reach_return_select_pack[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_reach_return_snapshot vs C C' lo D site s t w tf tstk cf stk ofr U f fs a suspended dyn /\
  wf_function t.rc_fn /\
  s.rc_inst.inst_opcode = RET /\ step_inst 0 C s.rc_inst s.rc_state = IntRet ret s.rc_state /\
  step_inst fuel C' t.rc_inst t.rc_state = IntRet ret t.rc_state /\ ret.iret_adopt_fmp = NONE /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state cf.cf_state s.rc_state) = SOME sp /\
  bind_outputs tf.cf_inst.inst_outputs ret.iret_values (merge_callee_state tf.cf_state t.rc_state) = SOME tp /\
  active_inst cf.cf_fn i (sp with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) /\
  active_inst tf.cf_fn ti (tp with vs_inst_idx := SUC tf.cf_state.vs_inst_idx) /\
  inl_R lo D ((inl_reach_return_cursor s cf stk i sp).rc_taint)
    (DRESTRICT w.rw_sites {id | FST id <> w.rw_owner}) dyn (inl_site_clone_ids site)
    (inl_reach_return_frame f cf.cf_inst.inst_outputs (next_inst sp)::fs) (next_inst tp) ==>
  inl_reach_aligned vs C C' lo D site
    (inl_reach_return_cursor s cf stk i sp) (inl_reach_return_cursor t tf tstk ti tp)
    (inl_reach_return_witness w cf sp ti tp ofr U f fs a suspended dyn)
Proof
  strip_tac >>
  `inl_reach_guarded vs C (inl_reach_return_cursor s cf stk i sp)` by
    (fs[inl_reach_aligned_def, inl_reach_return_snapshot_def, LET_THM] >>
     metis_tac[inl_reach_return_guarded]) >>
  qabbrev_tac `sites = DRESTRICT w.rw_sites {id | FST id <> w.rw_owner}` >>
  qabbrev_tac `q = inl_reach_return_cursor s cf stk i sp` >>
  qabbrev_tac `r = inl_reach_return_cursor t tf tstk ti tp` >>
  qabbrev_tac `f' = inl_reach_return_frame f cf.cf_inst.inst_outputs (next_inst sp)` >>
  qabbrev_tac `a' = a with <|ia_inst := ti; ia_state := next_inst tp|>` >>
  simp[inl_reach_return_witness_def, LET_THM, GSYM markerTheory.Abbrev_def] >>
  `dyn SUBMAP w.rw_dyn /\ w.rw_occ_stack = ofr::U` by fs[inl_reach_return_snapshot_def, LET_THM] >>
  drule_all inl_reach_return_maps >> simp[LET_THM, GSYM markerTheory.Abbrev_def] >>
  disch_then (qspecl_then [`r.rc_taint.t_var`, `q.rc_taint.t_var`] strip_assume_tac) >>
  qhdtm_x_assum `inl_reach_return_snapshot`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_reach_return_snapshot_def, LET_THM]) >>
  fs[GSYM markerTheory.Abbrev_def, Excl "inl_reach_return_cursor_def"] >>
  `q.rc_state = next_inst sp /\ r.rc_state = next_inst tp` by
    (imp_res_tac inl_reach_return_effect_fields >>
     simp[Abbr `q`, Abbr `r`, inl_reach_return_cursor_def, LET_THM, next_inst_def,
          arithmeticTheory.ADD1]) >>
  `inl_reach_active q /\ inl_reach_active r` by
    (imp_res_tac inl_reach_return_effect_fields >>
     fs[Abbr `q`, Abbr `r`, inl_reach_active_def, inl_reach_return_cursor_def,
        LET_THM, next_inst_def, arithmeticTheory.ADD1]) >>
  `inl_site_frame_position site f' fs a'` by
    (qunabbrev_tac `f'` >> qunabbrev_tac `a'` >>
     irule inl_reach_return_position >> simp[] >>
     qexistsl_tac [`s.rc_state`, `t.rc_state`, `tf.cf_inst.inst_outputs`, `ret.iret_values`] >>
     fs[inl_saved_frame_def]) >>
  `occ_frame_reachable vs C (cf::stk) s.rc_params s.rc_prov s.rc_taint
    s.rc_fn s.rc_inst s.rc_state w.rw_next w.rw_owner (ofr::U) w.rw_births w.rw_occ_params w.rw_occ /\
   occurrence_annotation_ok (dyn_floor C vs) w.rw_next w.rw_owner
    (ofr::U) w.rw_births w.rw_occ_params w.rw_occ (cf::stk) s.rc_params s.rc_prov s.rc_state /\
   inl_reach_active s /\ inl_at_activation vs C' w.rw_activation /\
   w.rw_activation.ia_fn = t.rc_fn /\ w.rw_activation.ia_inst = t.rc_inst /\
   w.rw_activation.ia_state = t.rc_state /\ inl_reach_shared_taint s.rc_taint t.rc_taint` by
    fs[inl_reach_aligned_def, inl_site_boundary_def] >>
  qhdtm_x_assum `inl_reach_aligned` kall_tac >>
  drule_all inl_reach_return_occurrence >> simp[LET_THM, GSYM markerTheory.Abbrev_def] >> strip_tac >>
  `inl_at_activation vs C' a'` by
    (qunabbrev_tac `a'` >>
     `next_inst tp = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx` by
       (imp_res_tac inl_reach_return_effect_fields >>
        simp[next_inst_def, arithmeticTheory.ADD1]) >>
     asm_rewrite_tac[] >> irule inl_reach_return_activation >> simp[] >>
     qexistsl_tac [`w.rw_activation`, `fuel`, `ret`] >> fs[] >> metis_tac[]) >>
  imp_res_tac inl_reach_return_effect_fields >>
  `q.rc_stack = stk /\ r.rc_stack = tstk /\ q.rc_params = cf.cf_params /\ r.rc_params = tf.cf_params /\
   f'.if_fn = q.rc_fn /\ f'.if_state = q.rc_state /\ f'.if_owner = ofr.of_owner /\
   f'.if_prov = q.rc_prov /\ f'.if_tvar = q.rc_taint.t_var /\ f'.if_var = f.if_var /\
   f'.if_occ = DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs)) /\
   a'.ia_fn = r.rc_fn /\ a'.ia_inst = r.rc_inst /\ a'.ia_state = r.rc_state /\
   a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry` by
    fs[Abbr `q`, Abbr `r`, Abbr `f'`, Abbr `a'`, inl_saved_frame_def,
       inl_reach_return_cursor_def, inl_reach_return_frame_def, LET_THM] >>
  qpat_assum `Abbrev (sites = _)` (SUBST_ALL_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[inl_reach_aligned_def, inl_site_boundary_def] >>
  rpt conj_tac
  >- metis_tac[]
  >- (irule inl_reach_return_available >> simp[] >>
      qexistsl_tac [`cf.cf_inst.inst_outputs`, `cf.cf_state`, `a.ia_state`,
        `s.rc_state`, `t.rc_state`, `ret.iret_values`] >> fs[inl_saved_frame_def] >> metis_tac[])
  >- (irule (INST_TYPE [alpha |-> ``:string``] inl_reach_return_coframe_available) >> simp[] >>
      qexistsl_tac [`cf.cf_inst.inst_outputs`, `f.if_var`, `a.ia_state`,
        `t.rc_state`, `ret.iret_values`] >> simp[])
  >- (strip_tac >> fs[next_inst_def, inl_saved_frame_def] >> metis_tac[])
  >- (fs[next_inst_def, inl_dynamic_geometry_def, inl_saved_frame_def] >> metis_tac[])
  >- (Cases_on `fs`
      >- (fs[] >> irule inl_reach_saved_activation_change >> qexists_tac `a` >> simp[]) >>
      rename1 `w.rw_suspended = (f,g::gs,a)::suspended` >>
      Cases_on `gs` >> fs[next_inst_def, inl_saved_frame_def] >>
      conj_tac >- metis_tac[] >>
      irule inl_reach_saved_activation_change >> qexists_tac `a` >> simp[])
  >- metis_tac[]
  >- metis_tac[]
  >- (simp[Abbr `r`, Abbr `f'`, inl_reach_return_cursor_def, LET_THM, next_inst_def] >>
      irule inl_reach_return_ghost >> simp[] >>
      qexistsl_tac [`s.rc_state`, `ret.iret_values`] >> fs[inl_saved_frame_def] >> metis_tac[])
  >- (simp[Abbr `r`, inl_reach_return_cursor_def, LET_THM] >>
      irule inl_reach_return_coframe_ghost >> simp[])
  >- fs[inl_reach_shared_taint_def, Abbr `q`, Abbr `r`, inl_reach_return_cursor_def, LET_THM]
  >- fs[Abbr `q`, Abbr `r`, inl_reach_return_cursor_def, LET_THM]
  >> Cases_on `fs` >> fs[] >>
  rename1 `w.rw_suspended = (f,g::gs,a)::suspended` >> Cases_on `gs` >> fs[]
QED

Theorem inl_reach_retained_return_select:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ o1_run_state_ok vs /\
  inliner_guarded_access lo C vs /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  MEM s.rc_fn (reachable_ctx C).ctx_functions /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [] /\
  wf_function t.rc_fn /\
  inl_reach_return_snapshot vs C C' lo D site s t w tf tstk cf stk ofr U f fs a suspended dyn /\
  t.rc_inst.inst_opcode = RET /\ step_inst fuel C' t.rc_inst t.rc_state = IntRet ret te /\
  bind_outputs tf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state tf.cf_state te)) = SOME tp /\
  active_inst tf.cf_fn ti (tp with vs_inst_idx := SUC tf.cf_state.vs_inst_idx) ==>
  ?i sp w'.
    let q = inl_reach_return_cursor s cf stk i sp;
        r = inl_reach_return_cursor t tf tstk ti tp in
    inl_reach_aligned vs C C' lo D site q r w' /\
    w'.rw_occ_stack = U /\ w'.rw_suspended = suspended /\ w'.rw_coframes = fs /\
    w'.rw_owner = ofr.of_owner /\ w'.rw_occ_params = ofr.of_params /\
    w'.rw_sites = DRESTRICT w.rw_sites {id | FST id <> w.rw_owner} /\ w'.rw_dyn = dyn /\
    w'.rw_activation.ia_fn = a.ia_fn /\ w'.rw_activation.ia_entry = a.ia_entry /\
    q.rc_stack = stk /\ q.rc_params = cf.cf_params /\
    q.rc_state.vs_params = cf.cf_state.vs_params /\
    r.rc_stack = tstk /\ r.rc_params = tf.cf_params /\
    r.rc_state.vs_params = tf.cf_state.vs_params
Proof
  simp[LET_THM] >> strip_tac >>
  `s.rc_inst.inst_opcode = RET /\ step_inst 0 C s.rc_inst s.rc_state = IntRet ret s.rc_state /\
   ret.iret_adopt_fmp = NONE /\ te = t.rc_state` by metis_tac[inl_reach_return_replay] >>
  `s.rc_state.vs_call_ctx = cf.cf_state.vs_call_ctx` by
    (`inl_reach_guarded vs C s` by fs[inl_reach_aligned_def] >>
     `s.rc_stack = cf::stk` by fs[inl_reach_return_snapshot_def] >>
     fs[inl_reach_guarded_def] >> drule guarded_frame_reachable_plain >>
     disch_then (mp_tac o MATCH_MP ptr_reachable_stack_call_ctx) >> simp[]) >>
  qabbrev_tac `sites = DRESTRICT w.rw_sites {id | FST id <> w.rw_owner}` >>
  `sites SUBMAP w.rw_sites` by simp[Abbr `sites`] >>
  `inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
    (w.rw_frame::w.rw_coframes) t.rc_state /\ w.rw_frame.if_state = s.rc_state` by
    gvs[inl_reach_aligned_def,inl_site_boundary_def] >>
  `dyn SUBMAP w.rw_dyn` by fs[inl_reach_return_snapshot_def] >>
  `inl_site_memory_agree sites dyn lo s.rc_taint.t_mem s.rc_state.vs_memory t.rc_state.vs_memory /\
   ld_shared_agree D s.rc_state.vs_call_ctx.cc_address s.rc_taint s.rc_state t.rc_state /\
   s.rc_state.vs_returndata = t.rc_state.vs_returndata` by
    (drule_all inl_reach_return_memory >> simp[]) >>
  `bind_outputs tf.cf_inst.inst_outputs ret.iret_values
      (merge_callee_state tf.cf_state t.rc_state) = SOME tp` by
    fs[adopt_return_fmp_def] >>
  `?sp. bind_outputs cf.cf_inst.inst_outputs ret.iret_values
           (merge_callee_state cf.cf_state s.rc_state) = SOME sp /\
        inl_R lo D (s.rc_taint with t_var := DRESTRICT f.if_tvar
          (COMPL (set cf.cf_inst.inst_outputs))) sites dyn (inl_site_clone_ids site)
          (inl_reach_return_frame f cf.cf_inst.inst_outputs (next_inst sp)::fs) (next_inst tp)` by
    (qhdtm_assum `inl_reach_return_snapshot`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_reach_return_snapshot_def, LET_THM]) >>
     `f.if_state = cf.cf_state` by fs[inl_saved_frame_def] >>
     `ld_shared_agree D f.if_state.vs_call_ctx.cc_address s.rc_taint s.rc_state t.rc_state` by
       metis_tac[] >>
     qpat_assum `Abbrev (sites = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     `bind_outputs (MAP f.if_var cf.cf_inst.inst_outputs) ret.iret_values
         (merge_callee_state a.ia_state t.rc_state) = SOME tp` by metis_tac[] >>
     drule_all inl_reach_return_values_exact >> simp[]) >>
  `?i. active_inst cf.cf_fn i (sp with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)` by
    (fs[inl_reach_return_snapshot_def] >>
     drule_all inl_reach_return_next_active >>
     drule inl_reach_return_effect_fields >> simp[next_inst_def, arithmeticTheory.ADD1]) >>
  qexistsl_tac [`i`,`sp`, `inl_reach_return_witness w cf sp ti tp ofr U f fs a suspended dyn`] >>
  reverse conj_tac
  >- (imp_res_tac inl_reach_return_effect_fields >>
      simp[inl_reach_return_witness_def, inl_reach_return_cursor_def, LET_THM]) >>
  `f.if_tvar = cf.cf_tvar` by fs[inl_reach_return_snapshot_def, inl_saved_frame_def] >>
  qunabbrev_tac `sites` >>
  irule inl_reach_return_select_pack >> simp[inl_reach_return_cursor_def, LET_THM] >>
  reverse conj_tac >- fs[] >> qexists_tac `fuel` >> fs[]
QED
