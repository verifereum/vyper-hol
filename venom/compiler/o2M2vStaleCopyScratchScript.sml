(* Extend the landed copy-link ghost invariant to execution histories:
   staleness propagates along available copy links, and stale variables
   stay in the domain of the provenance map. The history induction carries
   just these two new facts; history erasure supplies the landed invariant. *)
Theory o2M2vStaleCopyScratch
Ancestors
  o2AssignElimGhost o2DseStale frameExecutionHistory
  assignElimDefs ptrDiscipline o1PassLift o1FrameLockstep contextCodegenRel
  venomWf venomInst venomState finite_map list pred_set option
  venomExecProofs venomInstProofs venomExecSemantics assignElimReach
  frameCfgBoundary frameHistoryInstructions frameHistoryCfg o2AssignElimWindow
  ptrSafeRun simplifyCfgMergeRuns frameOriginHistoryPreservation o2PtrProvenance

Theorem first_prov_find:
  !ops G op.
    FIND (\a. IS_SOME (op_prov G a)) ops = SOME op ==>
    first_prov G ops = op_prov G op /\ op_prov G op <> NONE
Proof
  Induct >> simp[FIND_thm, first_prov_def] >> qx_gen_tac `a` >> rpt gen_tac >>
  Cases_on `op_prov G a` >> simp[] >> strip_tac >> gvs[]
QED

Theorem dse_stale_step_unwritten:
  ~MEM x i.inst_outputs ==>
  (x IN dse_stale_step G stale i s <=>
   x IN stale \/ (i.inst_opcode = DALLOCA /\
     ?b z. FLOOKUP G x = SOME (b,z) /\ z <> 0 /\
           w2n s.vs_initial_fmp <= b /\ w2n s.vs_fmp < b + z))
Proof
  strip_tac >> simp[dse_stale_step_def] >>
  rpt (CASE_TAC >> gvs[])
QED

Theorem dse_stale_step_prov_domain:
  stale SUBSET FDOM G ==>
  dse_stale_step G stale i s SUBSET FDOM (step_prov PG G i t)
Proof
  simp[SUBSET_DEF, TO_FLOOKUP, step_prov_def, FLOOKUP_set_prov] >>
  strip_tac >> gen_tac >> Cases_on `MEM x i.inst_outputs`
  >- (simp[dse_stale_step_def] >> IF_CASES_TAC >> simp[] >>
      IF_CASES_TAC >> simp[] >>
      rpt (CASE_TAC >> gvs[]) >>
      strip_tac >> gvs[] >>
      drule first_prov_find >> strip_tac >> gvs[out_prov_def]) >>
  simp[dse_stale_step_unwritten] >> metis_tac[optionTheory.NOT_NONE_SOME]
QED

Theorem dse_stale_phis_prov_domain:
  !is. stale SUBSET FDOM G ==>
    dse_stale_phis prev stale is SUBSET FDOM (phis_prov prev G is)
Proof
  Induct >> simp[dse_stale_phis_def, phis_prov_def] >>
  qx_gen_tac `i` >> Cases_on `i.inst_opcode = PHI` >> simp[] >>
  strip_tac >>
  `dse_stale_phis prev stale is SUBSET FDOM (phis_prov prev G is)` by simp[] >>
  fs[SUBSET_DEF, TO_FLOOKUP, FLOOKUP_set_prov] >>
  gen_tac >> Cases_on `MEM x i.inst_outputs` >>
  simp[] >> rpt (CASE_TAC >> gvs[]) >>
  strip_tac >> gvs[] >>
  gvs[phi_prov_def, op_prov_def]
QED

(* ae_copy_ghost_at, and at the same copy links a stale src has a stale v. *)
Definition ae_copy_ghost_stale_at_def:
  ae_copy_ghost_stale_at fn i s G tv stale <=>
    ae_copy_ghost_at fn i s G tv /\
    !bb v src. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      FLOOKUP (assign_elim_copy fn) v = SOME src /\
      def_available_at fn bb (SOME i) v ==>
      !w. src = Var w /\ w IN stale ==> v IN stale
End

Definition ae_stale_links_def:
  ae_stale_links fn i s stale <=>
    !bb v w. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      FLOOKUP (assign_elim_copy fn) v = SOME (Var w) /\
      def_available_at fn bb (SOME i) v /\ w IN stale ==> v IN stale
End

Theorem ae_copy_ghost_stale_alt[local]:
  ae_copy_ghost_stale_at fn i s G tv stale <=>
    ae_copy_ghost_at fn i s G tv /\ ae_stale_links fn i s stale
Proof
  simp[ae_copy_ghost_stale_at_def, ae_stale_links_def] >> metis_tac[]
QED

Theorem stale_link_step_unwritten:
  ~MEM w i.inst_outputs /\ ~MEM v i.inst_outputs /\
  FLOOKUP G v = FLOOKUP G w /\ (w IN stale ==> v IN stale) /\
  w IN dse_stale_step G stale i s ==>
  v IN dse_stale_step G stale i s
Proof
  strip_tac >> qpat_x_assum `w IN dse_stale_step _ _ _ _` mp_tac >>
  simp[dse_stale_step_unwritten] >> metis_tac[]
QED

Theorem ae_stale_links_successor[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  active_inst fn i s /\ active_inst fn j (t with vs_inst_idx := SUC s.vs_inst_idx) /\
  t.vs_current_bb = s.vs_current_bb /\ ae_stale_links fn i s stale /\
  (!v w. i.inst_opcode = ASSIGN /\ i.inst_outputs = [v] /\
         i.inst_operands = [Var w] /\ w IN next ==> v IN next) /\
  (!bb v w. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      FLOOKUP (assign_elim_copy fn) v = SOME (Var w) /\
      def_available_at fn bb (SOME i) v /\
      ~MEM v i.inst_outputs /\ ~MEM w i.inst_outputs /\
      (w IN stale ==> v IN stale) /\ w IN next ==> v IN next) ==>
  ae_stale_links fn j (t with vs_inst_idx := SUC s.vs_inst_idx) next
Proof
  strip_tac >> fs[ae_stale_links_def] >> rpt gen_tac >> strip_tac >>
  drule_then assume_tac lookup_block_MEM >>
  drule_then assume_tac lookup_block_label >>
  fs[active_inst_def] >>
  rename1 `EL s.vs_inst_idx before.bb_instructions = i` >>
  rename1 `EL (SUC s.vs_inst_idx) after.bb_instructions = j` >>
  `before = bb /\ after = bb` by metis_tac[same_label_same_block] >> gvs[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `EL s.vs_inst_idx bb.bb_instructions = EL s.vs_inst_idx bb.bb_instructions` by simp[] >>
  drule_all ae_copy_succ_cases >> simp[] >> strip_tac >> metis_tac[]
QED

Theorem ae_stale_links_next[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  active_inst fn i s /\ active_inst fn j (t with vs_inst_idx := SUC s.vs_inst_idx) /\
  ae_copy_ghost_at fn i s G tv /\ ae_stale_links fn i s stale /\
  stale SUBSET FDOM G /\ ~is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK t ==>
  ae_stale_links fn j (t with vs_inst_idx := SUC s.vs_inst_idx) (dse_stale_step G stale i s)
Proof
  strip_tac >> drule_all step_preserves_control_flow >> strip_tac >>
  irule ae_stale_links_successor >> simp[] >>
  qexistsl_tac [`i`,`stale`] >> simp[] >> reverse conj_tac
  >- (rpt strip_tac >>
      `w IN stale ==> FLOOKUP G w <> NONE` by
        (gvs[SUBSET_DEF, TO_FLOOKUP]) >>
      Cases_on `w IN stale` >> Cases_on `FLOOKUP G w` >>
      gvs[dse_stale_step_def, FIND_thm, op_prov_def]) >>
  rpt strip_tac >> irule stale_link_step_unwritten >> simp[] >> qexists_tac `w` >> simp[] >>
  qpat_x_assum `ae_copy_ghost_at _ _ _ _ _` mp_tac >> simp[ae_copy_ghost_at_def] >>
  disch_then (qspecl_then [`v`,`Var w`] mp_tac) >> simp[op_prov_def]
QED

Theorem ae_stale_links_resume[local]:
  wf_function f.cf_fn /\ ssa_form f.cf_fn /\ fn_defs_reach_uses f.cf_fn /\
  f.cf_inst.inst_opcode = INVOKE /\ active_inst f.cf_fn f.cf_inst f.cf_state /\
  active_inst f.cf_fn j (t with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
  t.vs_current_bb = f.cf_state.vs_current_bb /\
  ae_stale_links f.cf_fn f.cf_inst f.cf_state stale ==>
  ae_stale_links f.cf_fn j (t with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
    (stale DIFF set f.cf_inst.inst_outputs)
Proof
  strip_tac >> irule ae_stale_links_successor >> simp[] >>
  qexistsl_tac [`f.cf_inst`,`stale`] >> simp[]
QED

Theorem origin_phi_writes_prefix:
  !is. v IN origin_phi_writes is <=>
    ?i. MEM i (TAKE (phi_prefix_length is) is) /\ MEM v i.inst_outputs
Proof
  Induct >> simp[phi_prefix_length_def, origin_phi_writes_def] >>
  qx_gen_tac `i` >> Cases_on `i.inst_opcode = PHI` >> simp[] >> metis_tac[]
QED

Theorem ae_stale_links_block[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  fn_reachable fn s.vs_current_bb /\ active_inst fn i s /\ active_inst fn j entered /\
  ae_stale_links fn i s stale /\
  is_terminator i.inst_opcode /\ step_inst fuel C i s = OK t /\
  ~t.vs_halted /\ enters_block fn t entered ==>
  ae_stale_links fn j entered
    (case lookup_block t.vs_current_bb fn.fn_blocks of
       NONE => stale
     | SOME bb => dse_stale_phis t.vs_prev_bb stale bb.bb_instructions)
Proof
  strip_tac >> drule_all active_terminator_cfg_transition >> strip_tac >>
  drule enters_block_control_labels >> strip_tac >>
  drule enters_block_entry_index >> strip_tac >>
  drule_all scfg_active_terminator_last >> strip_tac >>
  fs[ae_stale_links_def] >> rpt gen_tac >> strip_tac >>
  drule_then assume_tac lookup_block_MEM >> drule_then assume_tac lookup_block_label >>
  fs[active_inst_def] >>
  rename1 `lookup_block t.vs_current_bb fn.fn_blocks = SOME dest` >>
  rename1 `EL (phi_prefix_length phi_bb.bb_instructions) cur.bb_instructions = j` >>
  rename1 `i = LAST old.bb_instructions` >>
  `cur = dest /\ phi_bb = dest` by metis_tac[same_label_same_block] >> gvs[] >>
  rename1 `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb` >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME old` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `def_available_at fn old (SOME (LAST old.bb_instructions)) v` by
    (irule assign_elim_copy_pred_available >> simp[] >>
     qexists_tac `bb` >> simp[]) >>
  `!a. MEM a (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) ==>
       ~MEM v a.inst_outputs /\ ~MEM w a.inst_outputs` by
    metis_tac[assign_elim_copy_phi_no_write] >>
  `v NOTIN origin_phi_writes bb.bb_instructions /\
   w NOTIN origin_phi_writes bb.bb_instructions` by
    (simp[origin_phi_writes_prefix] >> metis_tac[]) >>
  fs[dse_stale_phis_unwritten] >> metis_tac[]
QED

Theorem ae_stale_links_history:
  !vs C stk PG G tn fn inst s hs h.
    frame_history vs C stk PG G tn fn inst s hs h ==>
    EVERY (\fn. wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn) C.ctx_functions ==>
    ae_stale_links fn inst s (dse_stale_vars fn PG h) /\
    dse_stale_vars fn PG h SUBSET FDOM G /\
    LIST_REL (\f h0.
      ae_stale_links f.cf_fn f.cf_inst f.cf_state (dse_stale_vars f.cf_fn f.cf_params h0) /\
      dse_stale_vars f.cf_fn f.cf_params h0 SUBSET FDOM f.cf_prov) stk hs
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac
  >- simp[dse_stale_vars_def, dse_stale_observe_def, frame_prov_observe_def, ae_stale_links_def]
  >- suspend "next"
  >- suspend "block"
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
      first_x_assum (drule_then strip_assume_tac) >>
      simp[dse_stale_vars_def, dse_stale_observe_def, frame_prov_observe_def, ae_stale_links_def] >>
      fs[dse_stale_vars_def, ae_stale_links_def])
  >- suspend "return"
QED

Resume ae_stale_links_history[next]:
  rpt gen_tac >> strip_tac >> disch_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  drule_then assume_tac frame_history_erasure >>
  drule_all_then strip_assume_tac ae_copy_ghost_reachable >>
  drule_then (fn th => simp[th]) dse_stale_vars_append >>
  conj_tac >- (irule ae_stale_links_next >> fs[EVERY_MEM] >>
    conj_tac >- (qexistsl_tac [`C`,`fuel`] >> simp[]) >>
    qexists_tac `tn.t_var` >> simp[]) >>
  simp[dse_stale_step_prov_domain]
QED

Resume ae_stale_links_history[block]:
  rpt gen_tac >> strip_tac >> disch_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  drule_then assume_tac frame_history_erasure >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `EVERY wf_function C.ctx_functions` by fs[EVERY_MEM] >>
  drule_all_then assume_tac ae_frame_block_reachable >>
  drule enters_block_control_labels >> strip_tac >>
  drule_then (fn th => simp[th]) dse_stale_vars_append >>
  conj_tac >- (irule ae_stale_links_block >> fs[EVERY_MEM] >>
    qexistsl_tac [`C`,`fuel`,`inst`,`s`] >> simp[]) >>
  simp[entry_prov_def] >> CASE_TAC >> simp[dse_stale_phis_prov_domain]
QED

Resume ae_stale_links_history[return]:
  rpt gen_tac >> strip_tac >> disch_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  drule_then assume_tac frame_history_erasure >>
  drule_all_then strip_assume_tac ae_copy_ghost_reachable >>
  drule return_binding_current_bb >> strip_tac >>
  fs[LIST_REL_def, EVERY_DEF] >>
  drule_then (fn th => simp[th]) dse_stale_vars_resume >>
  conj_tac >- (irule ae_stale_links_resume >> fs[EVERY_MEM]) >>
  fs[SUBSET_DEF, FDOM_DRESTRICT]
QED

Finalise ae_stale_links_history

Theorem ae_copy_ghost_history:
  !vs C stk PG G tn fn inst s hs h.
  frame_history vs C stk PG G tn fn inst s hs h ==>
  EVERY (\fn. wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn) C.ctx_functions ==>
  MEM fn C.ctx_functions /\
  ae_copy_ghost_stale_at fn inst s G tn.t_var (dse_stale_vars fn PG h) /\
  dse_stale_vars fn PG h SUBSET FDOM G /\
  LIST_REL (\f h0. MEM f.cf_fn C.ctx_functions /\ active_inst f.cf_fn f.cf_inst f.cf_state /\
     f.cf_inst.inst_opcode = INVOKE /\
     ae_copy_ghost_stale_at f.cf_fn f.cf_inst f.cf_state f.cf_prov f.cf_tvar
       (dse_stale_vars f.cf_fn f.cf_params h0) /\
     dse_stale_vars f.cf_fn f.cf_params h0 SUBSET FDOM f.cf_prov) stk hs
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  drule_all_then strip_assume_tac ae_stale_links_history >>
  drule_then assume_tac frame_history_erasure >>
  drule_all_then strip_assume_tac ae_copy_ghost_reachable >>
  simp[ae_copy_ghost_stale_alt] >>
  fs[LIST_REL_EL_EQN, EVERY_EL] >> metis_tac[]
QED
