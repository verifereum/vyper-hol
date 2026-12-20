Theory loadElimPhiTransport
Ancestors
  loadElimTargetWrites loadElimOperationalHistory loadElimHistoryHelpers
  loadElimMemoryRel loadElimPaddedSimHelpers stateFrame
  venomExecSemantics venomState list abiEncoderObserver

Theorem le_snapshot_batch_transport:
  !xs s t s'.
    R s t /\
    (!x y v w. R x y ==> R (update_var v w x) (update_var v w y)) /\
    (!j. MEM j xs ==> read s j = read t j) /\
    le_snapshot_batch read s xs = SOME s' ==>
    ?t'. le_snapshot_batch read t xs = SOME t' /\ R s' t'
Proof
  Induct >- simp[le_snapshot_batch_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[le_snapshot_batch_def, AllCaseEqs()] >>
  qpat_x_assum `!s t s'. _ /\ _ /\ le_snapshot_batch read s xs = SOME s' ==> _`
    (qspecl_then [`s`, `t`, `t'`] mp_tac) >>
  (impl_tac >- metis_tac[]) >>
  strip_tac >> simp[] >> metis_tac[]
QED

Theorem le_eval_phis_transport:
  R s t /\
  (!x y v w. R x y ==> R (update_var v w x) (update_var v w y)) /\
  (!j. MEM j (le_phi_prefix js) ==> eval_one_phi s j = eval_one_phi t j) /\
  eval_phis s js = OK s' ==>
  ?t'. eval_phis t js = OK t' /\ R s' t'
Proof
  simp[le_eval_phis_snapshot] >>
  metis_tac[le_snapshot_batch_transport]
QED

Triviality le_snapshot_batch_fresh_prefix:
  !prefix.
    le_snapshot_batch read u rest = SOME p /\ padded_exec_equiv G s p /\
    (!j. MEM j prefix ==> ?v w. read u j = SOME (v,w) /\ v IN G) ==>
    ?q. le_snapshot_batch read u (prefix ++ rest) = SOME q /\ padded_exec_equiv G s q
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  `?v w. read u h = SOME (v,w) /\ v IN G` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  `?q. le_snapshot_batch read u (prefix ++ rest) = SOME q /\ padded_exec_equiv G s q` by
    (first_x_assum irule >> simp[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  simp[le_snapshot_batch_def] >>
  fs[padded_exec_equiv_def, execution_frame_def, lookup_var_def, update_var_def,
     venomStateTheory.read_memory_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  metis_tac[]
QED

Theorem le_eval_phis_prepend_fresh:
  padded_exec_equiv G u r /\ eval_phis u source = OK p /\
  le_phi_prefix target = fresh ++ le_phi_prefix source /\
  (!j. MEM j (le_phi_prefix source) ==> eval_one_phi u j = eval_one_phi r j) /\
  (!j. MEM j fresh ==> ?v w. eval_one_phi r j = SOME (v,w) /\ v IN G) ==>
  ?q. eval_phis r target = OK q /\ padded_exec_equiv G p q
Proof
  simp[le_eval_phis_snapshot] >> strip_tac >>
  `?q. le_snapshot_batch eval_one_phi r (le_phi_prefix source) = SOME q /\
    padded_exec_equiv G p q` by
    (irule le_snapshot_batch_transport >> simp[padded_exec_equiv_update_var] >>
     qexists `u` >> simp[]) >>
  metis_tac[le_snapshot_batch_fresh_prefix]
QED

Theorem le_eval_phis_prefix_eq:
  le_phi_prefix xs = le_phi_prefix ys ==>
  eval_phis s xs = eval_phis s ys
Proof
  metis_tac[loadElimOccurrenceCoverageTheory.le_phi_prefix_take, eval_phis_prefix]
QED

Triviality resolve_phi_MEM:
  !prev ops val_op.
    resolve_phi prev ops = SOME val_op ==> MEM val_op ops
Proof
  ho_match_mp_tac venomExecSemanticsTheory.resolve_phi_ind >>
  rw[resolve_phi_def] >> gvs[] >> res_tac >> simp[]
QED

Theorem le_eval_one_phi_agreement:
  s.vs_prev_bb = t.vs_prev_bb /\ s.vs_labels = t.vs_labels /\
  (!v. MEM (Var v) inst.inst_operands ==> lookup_var v s = lookup_var v t) ==>
  eval_one_phi s inst = eval_one_phi t inst
Proof
  strip_tac >>
  `!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
    (Cases >> simp[eval_operand_def] >> metis_tac[]) >>
  simp[eval_one_phi_def] >>
  Cases_on `inst.inst_outputs` >- simp[] >>
  Cases_on `t'` >> simp[] >>
  Cases_on `t.vs_prev_bb` >> simp[] >>
  Cases_on `resolve_phi x inst.inst_operands` >> simp[] >>
  drule resolve_phi_MEM >>
  strip_tac >> metis_tac[]
QED

Theorem le_configured_rest_phis_transport:
  le_configured_context ctx /\ R s t /\
  (!x y v w. R x y ==> R (update_var v w x) (update_var v w y)) /\
  s.vs_prev_bb = t.vs_prev_bb /\ s.vs_labels = t.vs_labels /\
  (!j v. MEM j (le_phi_prefix js) /\ MEM (Var v) j.inst_operands ==>
         lookup_var v s = lookup_var v t) /\
  eval_phis s js = OK s' ==>
  ?t'. eval_phis t (MAPi (\n i. load_elim_inst ctx actions (lats n) i) js) = OK t' /\
       R s' t'
Proof
  strip_tac >>
  `eval_phis t (MAPi (\n i. load_elim_inst ctx actions (lats n) i) js) =
   eval_phis t js` by
    (irule le_eval_phis_prefix_eq >> simp[le_configured_transformed_phi_prefix]) >>
  simp[] >> irule le_eval_phis_transport >>
  conj_tac >- simp[] >> qexists_tac `s` >> simp[] >>
  rpt strip_tac >> irule le_eval_one_phi_agreement >> simp[] >> metis_tac[]
QED

Theorem le_snapshot_batch_controls:
  !xs r q. le_snapshot_batch read r xs = SOME q ==>
    q.vs_current_bb = r.vs_current_bb /\
    q.vs_inst_idx = r.vs_inst_idx /\ q.vs_prev_bb = r.vs_prev_bb /\
    q.vs_labels = r.vs_labels
Proof
  Induct >> simp[le_snapshot_batch_def] >> rpt gen_tac >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[update_var_def] >>
  first_x_assum drule >> simp[]
QED

Triviality le_snapshot_batch_suffix_success:
  !xs ys read r q. le_snapshot_batch read r (xs ++ ys) = SOME q ==>
    ?p. le_snapshot_batch read r ys = SOME p
Proof
  Induct >> simp[le_snapshot_batch_def] >>
  rpt gen_tac >> simp[AllCaseEqs()] >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Theorem le_eval_phis_suffix_success:
  le_phi_prefix target = fresh ++ le_phi_prefix source /\
  (!j. MEM j (le_phi_prefix source) ==> eval_one_phi r j = eval_one_phi u j) /\
  eval_phis r target = OK q ==>
  ?p. eval_phis u source = OK p
Proof
  simp[le_eval_phis_snapshot] >> strip_tac >>
  `?p. le_snapshot_batch eval_one_phi r (le_phi_prefix source) = SOME p` by
    metis_tac[le_snapshot_batch_suffix_success] >>
  pop_assum strip_assume_tac >>
  `eval_phis r source = OK p` by simp[le_eval_phis_snapshot] >>
  mp_tac (Q.INST [`R` |-> `\(s:venom_state) (t:venom_state). T`,
    `s` |-> `r`, `t` |-> `u`, `js` |-> `source`, `s'` |-> `p`]
    le_eval_phis_transport) >>
  simp[le_eval_phis_snapshot]
QED
