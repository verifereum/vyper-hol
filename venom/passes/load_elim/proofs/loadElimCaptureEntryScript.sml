Theory loadElimCaptureEntry
Ancestors
  loadElimCaptureInvariant loadElimFrozenLattice loadElimDefs
  loadElimOccurrence loadElimKeyRead venomExecSemantics list rich_list

Theorem le_latest_captures_phi:
  le_latest_captures m ctx cfg result actions sites demanded h r /\
  (!pa. MEM pa actions /\ bb.bb_label <> pa.pa_join_lbl ==>
    lookup_var pa.pa_phi_out q = lookup_var pa.pa_phi_out r) /\
  (!pa key lbl inst su su'. MEM pa actions /\ bb.bb_label = pa.pa_join_lbl /\
    compute_phi_action su m cfg result key lbl inst = SOME (pa,su') ==>
    ?w. lookup_var pa.pa_phi_out q = SOME w /\
      (demanded h u key ==>
       le_key_read_at (sites h u) ctx.lctx_addr_space key u = SOME w)) ==>
  le_latest_captures m ctx cfg result actions sites demanded (h ++ [PhiOcc bb u p]) q
Proof
  simp[le_latest_captures_def] >> rpt strip_tac >>
  qpat_x_assum `_ ++ [_] = _` mp_tac >>
  once_rewrite_tac[APPEND_EQ_APPEND] >> strip_tac >>
  gvs[APPEND_EQ_CONS] >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED

Theorem le_occ_prefix_actual_phis_captures:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  fn_entry_label original = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 (h ++ [PhiOcc bb u p]) i s /\
  le_configured_context ctx /\ result = load_analyze snapshot original /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  actions = FST (collect_phi_actions su m ctx (cfg_analyze original) result original fn) /\
  lookup_block bb.bb_label
    (FST (load_elim_one su ctx (cfg_analyze original) result original fn)).fn_blocks = SOME tb /\
  padded_exec_equiv G u r /\ u.vs_prev_bb = r.vs_prev_bb /\ u.vs_labels = r.vs_labels /\
  DISJOINT G (set (fn_all_vars original)) /\ DISJOINT G (set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) h r ==>
  ?q. eval_phis r tb.bb_instructions = OK q /\ padded_exec_equiv G p q /\
    q.vs_current_bb = r.vs_current_bb /\ q.vs_inst_idx = r.vs_inst_idx /\
    q.vs_prev_bb = r.vs_prev_bb /\ q.vs_labels = r.vs_labels /\
    le_latest_captures m ctx (cfg_analyze original) result actions
      (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) (h ++ [PhiOcc bb u p]) q
Proof
  strip_tac >>
  `le_occ_prefix C fn s0 (h ++ PhiOcc bb u p :: []) i s` by simp[] >>
  drule_all le_frozen_entry_phi_batch >> strip_tac >>
  qexists_tac `q` >> simp[] >>
  irule le_latest_captures_phi >> conj_tac
  >- (simp[SF ETA_ss] >> rpt strip_tac >> metis_tac[]) >>
  qexists_tac `r` >> gvs[]
QED

Theorem le_occ_prefix_actual_phis_captures_guarded:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  fn_entry_label original = SOME s0.vs_current_bb /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  (!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
    ?pb'. MEM pb' fn.fn_blocks /\ pb'.bb_label = pb.bb_label /\
      def_available_at fn pb' NONE v) /\
  le_occ_prefix C fn s0 (h ++ [PhiOcc bb u p]) i s /\
  le_configured_context ctx /\ le_configured_context snapshot /\ result = load_analyze snapshot original /\
  le_frozen_lattice_sound C original fn sites demanded
    ctx.lctx_addr_space result s0 /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  actions = FST (collect_phi_actions su m ctx (cfg_analyze original) result original fn) /\
  lookup_block bb.bb_label
    (FST (load_elim_one su ctx (cfg_analyze original) result original fn)).fn_blocks = SOME tb /\
  padded_exec_equiv G u r /\ u.vs_prev_bb = r.vs_prev_bb /\ u.vs_labels = r.vs_labels /\
  DISJOINT G (set (fn_all_vars original)) /\ DISJOINT G (set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    sites demanded h r ==>
  ?q. eval_phis r tb.bb_instructions = OK q /\ padded_exec_equiv G p q /\
    q.vs_current_bb = r.vs_current_bb /\ q.vs_inst_idx = r.vs_inst_idx /\
    q.vs_prev_bb = r.vs_prev_bb /\ q.vs_labels = r.vs_labels /\
    le_latest_captures m ctx (cfg_analyze original) result actions
      sites demanded (h ++ [PhiOcc bb u p]) q
Proof
  strip_tac >>
  `le_occ_prefix C fn s0 (h ++ PhiOcc bb u p :: []) i s` by simp[] >>
  drule_all le_frozen_entry_phi_batch_guarded >> strip_tac >>
  qexists_tac `q` >> simp[] >>
  irule le_latest_captures_phi >> conj_tac
  >- (simp[SF ETA_ss] >> rpt strip_tac >> metis_tac[]) >>
  qexists_tac `r` >> gvs[]
QED
