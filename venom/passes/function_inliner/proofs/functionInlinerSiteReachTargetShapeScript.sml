Theory functionInlinerSiteReachTargetShape
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteRun functionInlinerSiteGuard
  ptrDiscipline ctxLookupAgreeHelpers venomInst venomWf list

Theorem inl_reach_guarded_target_shape:
  inl_site_layout C C' id ist ist' site /\
  EVERY wf_function C.ctx_functions /\
  inl_reach_guarded vs C' t ==>
  wf_function t.rc_fn /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  inl_reach_active t
Proof
  strip_tac >> fs[inl_reach_guarded_def, inl_reach_active_def] >>
  (* A return restores the function selected at the saved caller's entry. *)
  `!vs X stk PG G tn fn inst s.
     frame_reachable F vs X stk PG G tn fn inst s ==>
     lookup_function fn.fn_name X.ctx_functions = SOME fn /\
     EVERY (\f. lookup_function f.cf_fn.fn_name X.ctx_functions =
                SOME f.cf_fn) stk /\
     active_inst fn inst s` by
    (ho_match_mp_tac frame_reachable_ind >> rpt conj_tac >>
     rpt gen_tac >> strip_tac >> gvs[] >>
     metis_tac[lookup_function_selected_name]) >>
  drule_then assume_tac guarded_frame_reachable_plain >>
  first_x_assum (drule_then strip_assume_tac) >>
  `wf_function t.rc_fn` by
    (`(!nm. lookup_function nm C'.ctx_functions =
         if nm = site.site_caller.fn_name then SOME site.site_target
         else lookup_function nm C.ctx_functions) /\
      wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
     qpat_x_assum `!nm. lookup_function nm C'.ctx_functions = _`
       (qspec_then `t.rc_fn.fn_name` mp_tac) >>
     Cases_on `t.rc_fn.fn_name = site.site_caller.fn_name` >> simp[] >>
     strip_tac >> gvs[] >>
     metis_tac[venomInstTheory.lookup_function_MEM, EVERY_MEM]) >>
  fs[wf_function_def]
QED
