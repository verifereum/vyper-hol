Theory loadElimStructuralBatchSuccess
Ancestors
  loadElimFrozenLattice loadElimOccurrencePredecessor loadElimPhiSuccess
  loadElimOriginHelpers loadElimRoundNames makeSsaCurrentWfSsa
  loadElimDefs venomExecSemantics venomWf list finite_map pred_set

Theorem le_occ_prefix_collected_phis_success_disjoint_structural:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  cfg_analyze fn = cfg_analyze original /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\ pre <> [] /\
  le_frozen_lattice_sound C original fn sites snapshot.lctx_addr_space
    (load_analyze snapshot original) s0 /\
  r.vs_prev_bb = u.vs_prev_bb /\
  DISJOINT G (set (fn_all_vars original)) /\
  (!v. v NOTIN G ==> lookup_var v u = lookup_var v r) /\
  eval_phis r rest = OK z ==>
  ?q. eval_phis r
    (phis_for_block (FST (collect_phi_actions su m ctx (cfg_analyze original)
      (load_analyze snapshot original) original fn)) bb.bb_label ++ rest) = OK q
Proof
  strip_tac >> drule_all le_occ_prefix_phi_predecessor >> strip_tac >>
  irule le_phis_for_block_success >>
  conj_tac >- metis_tac[] >>
  `r.vs_prev_bb = SOME prev.bb_label` by metis_tac[] >>
  qexists `prev.bb_label` >> simp[] >>
  rpt strip_tac >> drule collect_phi_actions_member >> strip_tac >>
  `bb.bb_label = pa.pa_join_lbl` by metis_tac[] >>
  drule_all le_frozen_predecessor_phi_value >> strip_tac >>
  `pred = prev.bb_label` by metis_tac[optionTheory.SOME_11] >>
  `MEM v (fn_all_vars original)` by
    (irule le_analyze_boundary_var_source >> metis_tac[MEM]) >>
  `v NOTIN G` by (fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  `lookup_var v r = SOME w` by metis_tac[] >>
  qpat_x_assum `pred = prev.bb_label` SUBST_ALL_TAC >>
  qexistsl [`pairs`, `v`, `w`] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (qpat_x_assum `MAP FST pairs = _` SUBST1_TAC >>
      MATCH_ACCEPT_TAC cfg_analyze_preds_distinct)
  >- first_assum ACCEPT_TAC >>
  first_assum ACCEPT_TAC
QED
