Theory functionInlinerSiteFitHistoryBlock
Ancestors
  functionInlinerSiteFitHistory functionInlinerSiteFitBlock
  frameJointTransition finite_map

Theorem inl_fit_live_history_block:
  inliner_checked_reachable vs C stk PG G tn fn i s /\
  inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_guarded_access lo C vs /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  inl_fit_live_history vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
  active_inst fn i s /\ is_terminator i.inst_opcode /\ step_inst fuel C i s = OK sp /\
  ~sp.vs_halted /\ enters_block fn sp sn /\ active_inst fn j sn ==>
  inl_fit_live_history vs C C' lo D site
    (JointConfig stk PG (entry_prov fn sp G) (entry_taint_vars fn sp tn) fn j sn
       oms (origin_entry fn sp om) hs
       (h ++ [OriginBlock fuel sp; OriginObserve
         (OriginSnapshot fn PG (entry_prov fn sp G) (origin_entry fn sp om) j sn)]))
Proof
  pure_rewrite_tac[inl_fit_live_history_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?n owner U B HP H f fs a ss sites dyn. _` strip_assume_tac >>
  drule_all inl_fit_block_at >> strip_tac >>
  qexistsl_tac [`n`,`owner`,`U`,`B`,`HP`,`entry_prov fn sp H`,`f'`,`fs`,`a'`,`ss`,`sites`,`dyn`] >>
  simp[] >> irule inl_fit_history_advance >> qexistsl_tac [`a`,`dyn`,`sites`] >>
  simp[SUBMAP_REFL]
QED
