Theory functionInlinerSiteFitHistoryCall
Ancestors
  functionInlinerSiteFitHistory functionInlinerSiteFitCall frameJointTransition

Theorem inl_fit_live_history_call:
  (case q of JointConfig stk PG G tn fn i s oms om hs h =>
     inliner_checked_reachable vs C stk PG G tn fn i s /\
     inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s) /\
  inl_fit_live_history vs C C' lo D site q /\ joint_transition C q NONE q' /\
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  o1_run_state_ok vs ==>
  inl_fit_live_history vs C C' lo D site q'
Proof
  Cases_on `q` >> PURE_REWRITE_TAC [inl_fit_live_history_def, joint_config_case_def] >> BETA_TAC >> rpt strip_tac >>
  rename1 `inl_fit_at _ _ _ _ _ _ _ n owner U B HP H head fs a suspended sites dyn` >>
  drule_all inl_fit_call_at >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  PURE_REWRITE_TAC [inl_fit_live_history_def] >>
  (qexistsl_tac [`SUC n`,`n`,`<|of_owner := owner; of_prov := H; of_params := HP|> :: U`,
                 `B`,`MAP (op_prov H) ops`,`FEMPTY`,`g`,`fs'`,`b`,`suspended'`,`sites`,`dyn`] >>
   conj_tac >- first_assum ACCEPT_TAC) >>
  gvs[] >>
  metis_tac[inl_fit_history_push_flat, inl_fit_history_push_retained]
QED
