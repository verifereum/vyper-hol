Theory o2FmpHandoffDynTrace
Ancestors
  o2FmpHandoffDynSep o2FmpHandoffFrame dftGasFromListTraceNames
  dftGasFromListTraceDefs o2FmpLoweringHandoffDefs o1PassLift o1LowerDloadShared
  decodeStopReach decodeAbortDefs contextCodegenRel runInstsProps instIdxIndep analysisSimDefs
  fmpStageRel venomExecSemantics venomInstProps venomState venomInst
  rich_list list arithmetic

Theorem fmp_handoff_dyn_entry_readings:
  !D X vs vs' fmp eom sm lo stk PG G tn p fl g g' ei s t gs.
    fmp_stretch_entry D X vs vs' fmp eom sm lo stk PG G tn p fl g g' ei s t ==>
    fmp_stretch_entry D X vs vs' fmp eom sm lo stk PG G tn p fl g g' ei s
      (t with vs_gas_readings := gs)
Proof
  simp[fmp_stretch_entry_def, LET_THM,
       fn_entry_state_def, ld_shared_agree_def] >>
  rpt strip_tac >> fs[]
QED

Triviality fmp_dyn_run_insts_fuel:
  !xs s. EVERY (\i. i.inst_opcode <> INVOKE) xs ==>
    run_insts k ctx xs s = run_insts k' ctx xs s
Proof
  Induct >> simp[run_insts_def] >> rpt strip_tac >>
  simp[step_inst_non_invoke] >> Cases_on `step_inst_base h s` >> simp[]
QED

Triviality fmp_dyn_run_insts_label:
  !xs s t. EVERY (\i. ~is_terminator i.inst_opcode) xs /\
    run_insts k ctx xs s = OK t ==> t.vs_current_bb = s.vs_current_bb
Proof
  Induct >> simp[run_insts_def] >> rpt gen_tac >>
  Cases_on `step_inst k ctx h s` >> simp[] >> rpt strip_tac >>
  drule_all step_preserves_control_flow >> strip_tac >> metis_tac[]
QED

Theorem fmp_dyn_frame_visits_append[simp]:
  o2FmpLoweringHandoffDefs$frame_visits p (xs ++ ys) =
    o2FmpLoweringHandoffDefs$frame_visits p xs ++ o2FmpLoweringHandoffDefs$frame_visits p ys
Proof
  simp[o2FmpLoweringHandoffDefsTheory.frame_visits_def, FILTER_APPEND_DISTRIB]
QED

Theorem fmp_dyn_trace_step[simp]:
  o2FmpLoweringHandoffDefs$frame_visits p (trace_step p d fuel ctx fn inst s) = []
Proof
  simp[o2FmpLoweringHandoffDefsTheory.frame_visits_def, FILTER_EQ_NIL, EVERY_MEM] >>
  mp_tac (CONJUNCT1 trace_regions) >> simp[EVERY_MEM] >>
  disch_tac >> qx_gen_tac `v` >> strip_tac >>
  first_x_assum drule >> Cases_on `v` >> PairCases_on `q` >> PairCases_on `r` >>
  simp[] >> metis_tac[frame_not_below_self]
QED

Theorem fmp_dyn_trace_block:
  get_instruction bb s.vs_inst_idx = SOME inst ==>
  o2FmpLoweringHandoffDefs$frame_visits p (trace_block p d fuel ctx fn bb s) =
    ((p,d,inst.inst_id),fn,inst,s) ::
      (case step_inst fuel ctx inst s of
         OK t => if is_terminator inst.inst_opcode then []
                 else o2FmpLoweringHandoffDefs$frame_visits p
                   (trace_block p d fuel ctx fn bb (t with vs_inst_idx := SUC s.vs_inst_idx))
       | _ => [])
Proof
  disch_then (SUBST1_TAC o MATCH_MP trace_block_visit) >>
  `!rest. o2FmpLoweringHandoffDefs$frame_visits p (((p,d,inst.inst_id),fn,inst,s)::rest) =
    ((p,d,inst.inst_id),fn,inst,s)::o2FmpLoweringHandoffDefs$frame_visits p rest` by
    simp[o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  asm_simp_tac bool_ss [] >> simp[] >>
  Cases_on `step_inst fuel ctx inst s` >>
  simp[o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[]
QED

Theorem fmp_dyn_trace_block_ind:
  (!s i. P s /\ get_instruction bb s.vs_inst_idx = SOME i ==>
     Q ((p,d,i.inst_id),fn,i,s)) /\
  (!s i t. P s /\ get_instruction bb s.vs_inst_idx = SOME i /\
     ~is_terminator i.inst_opcode /\ step_inst fuel ctx i s = OK t ==>
     P (t with vs_inst_idx := SUC s.vs_inst_idx)) ==>
  !s. P s ==>
    EVERY Q (o2FmpLoweringHandoffDefs$frame_visits p (trace_block p d fuel ctx fn bb s))
Proof
  strip_tac >>
  `!n s. n = LENGTH bb.bb_instructions - s.vs_inst_idx /\ P s ==>
    EVERY Q (o2FmpLoweringHandoffDefs$frame_visits p (trace_block p d fuel ctx fn bb s))`
    suffices_by metis_tac[] >>
  completeInduct_on `n` >> rpt strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- simp[Once trace_defs, o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`, `fuel`, `fn`, `d`, `ctx`] SUBST1_TAC) >> simp[] >>
  Cases_on `step_inst fuel ctx i s` >> simp[] >>
  rename1 `step_inst _ _ _ _ = OK t` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `LENGTH bb.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- fs[get_instruction_def, AllCaseEqs()] >>
  disch_then (qspec_then `t with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >> simp[] >>
  metis_tac[]
QED

Theorem fmp_dyn_trace_prefix:
  !n s t.
    s.vs_inst_idx + n <= LENGTH bb.bb_instructions /\
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE)
      (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) /\
    run_insts fuel ctx (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s = OK t ==>
    ?pre. LENGTH pre = n /\
      o2FmpLoweringHandoffDefs$frame_visits p (trace_block p d fuel ctx fn bb s) =
        pre ++ o2FmpLoweringHandoffDefs$frame_visits p
          (trace_block p d fuel ctx fn bb (t with vs_inst_idx := s.vs_inst_idx + n)) /\
      !j. j < n ==> ?i u.
        get_instruction bb (s.vs_inst_idx + j) = SOME i /\
        EL j pre = ((p,d,i.inst_id),fn,i,u with vs_inst_idx := s.vs_inst_idx + j) /\
        run_insts fuel ctx (TAKE j (DROP s.vs_inst_idx bb.bb_instructions)) s = OK u
Proof
  Induct_on `n` >- simp[run_insts_def] >>
  rpt gen_tac >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  qabbrev_tac `i = EL s.vs_inst_idx bb.bb_instructions` >>
  `get_instruction bb s.vs_inst_idx = SOME i` by simp[get_instruction_def, Abbr `i`] >>
  `DROP s.vs_inst_idx bb.bb_instructions = i :: DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
    simp[DROP_CONS_EL, Abbr `i`] >>
  fs[TAKE_def, run_insts_def] >>
  Cases_on `step_inst fuel ctx i s` >> gvs[] >>
  rename1 `step_inst fuel ctx i s = OK s1` >>
  qabbrev_tac `j1 = SUC s.vs_inst_idx` >>
  `run_insts fuel ctx (TAKE n (DROP j1 bb.bb_instructions)) (s1 with vs_inst_idx := j1) =
    OK (t with vs_inst_idx := j1)` by
    (irule EQ_TRANS >>
     qexists_tac `exec_result_map (\st. st with vs_inst_idx := j1)
       (run_insts fuel ctx (TAKE n (DROP j1 bb.bb_instructions)) s1)` >>
     simp[run_insts_idx_indep, exec_result_map_def, Abbr `j1`]) >>
  first_x_assum (qspecl_then [`s1 with vs_inst_idx := j1`, `t with vs_inst_idx := j1`] mp_tac) >>
  impl_tac >- (simp[Abbr `j1`] >> decide_tac) >>
  disch_then (qx_choose_then `pre` strip_assume_tac) >>
  `j1 + n = s.vs_inst_idx + SUC n` by simp[Abbr `j1`, ADD_CLAUSES] >>
  qexists_tac `((p,d,i.inst_id),fn,i,s)::pre` >>
  drule fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`, `fuel`, `fn`, `d`, `ctx`] assume_tac) >>
  conj_tac >- simp[] >> conj_tac >- fs[Abbr `j1`, ADD_CLAUSES] >>
  Cases_on `j` >> simp[]
  >- (qexists_tac `s` >> simp[venom_state_component_equality, run_insts_def]) >>
  rename1 `m < n` >> strip_tac >>
  first_x_assum (qspec_then `m` mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`i1`, `u1`] strip_assume_tac) >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE)
      (TAKE m (DROP j1 bb.bb_instructions))` by
    (qpat_x_assum `EVERY _ (TAKE n _)` mp_tac >>
     simp[EVERY_EL, EL_TAKE, LENGTH_TAKE_EQ, Abbr `j1`] >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  drule run_insts_idx_indep >>
  disch_then (qspecl_then [`fuel`, `ctx`, `s1`, `j1`] mp_tac) >>
  simp[] >> Cases_on `run_insts fuel ctx (TAKE m (DROP j1 bb.bb_instructions)) s1` >>
  gvs[exec_result_map_def] >>
  rename1 `run_insts _ _ _ s1 = OK u0` >>
  strip_tac >> qexists_tac `u0` >> gvs[Abbr `j1`, ADD_CLAUSES, TAKE_def, run_insts_def]
QED

Theorem fmp_dyn_trace_pure_decode:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  lookup_block pt.fdp_target.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  t.vs_current_bb = pt.fdp_target.vs_current_bb /\
  pure_decode_run (DROP t.vs_inst_idx bb.bb_instructions) t ==>
  EVERY (fmp_dyn_visit fr D pt)
    (o2FmpLoweringHandoffDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb t))
Proof
  strip_tac >> irule fmp_dyn_trace_block_ind >>
  qexists_tac `\s. s.vs_current_bb = pt.fdp_target.vs_current_bb /\
    pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s` >> simp[] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      conj_tac >- (drule_all step_preserves_control_flow >> simp[]) >>
      `DROP s.vs_inst_idx bb.bb_instructions = i::DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
        gvs[get_instruction_def, DROP_CONS_EL] >>
      fs[pure_decode_run_def] >>
      `i.inst_opcode <> INVOKE` by
        metis_tac[decode_fault_at_def, decode_window_opcode_facts, MEM] >>
      gvs[step_inst_non_invoke] >>
      gvs[decode_fault_at_def, step_inst_base_opcode_eqs]) >>
  rpt strip_tac >> simp[fmp_dyn_visit_def]
QED

Theorem fmp_dyn_trace_decode_stop:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  lookup_block pt.fdp_target.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  get_instruction bb pt.fdp_target.vs_inst_idx = SOME pt.fdp_inst /\
  decode_abort_prefix_at bb pt.fdp_target ==>
  EVERY (fmp_dyn_visit fr D pt)
    (o2FmpLoweringHandoffDefs$frame_visits []
      (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb pt.fdp_target))
Proof
  strip_tac >> drule fmp_dyn_trace_block >>
  disch_then (qspecl_then [`[]`, `fuel`, `fr.hfr_fn'`, `d`, `fr.hfr_target`] SUBST1_TAC) >>
  simp[] >> conj_tac >- simp[fmp_dyn_visit_def] >>
  Cases_on `step_inst fuel fr.hfr_target pt.fdp_inst pt.fdp_target` >> simp[] >>
  rename1 `step_inst _ _ _ _ = OK t` >>
  Cases_on `is_terminator pt.fdp_inst.inst_opcode` >> simp[] >>
  drule_all decode_abort_prefix_step_ok >> strip_tac >>
  irule fmp_dyn_trace_pure_decode >> simp[] >>
  drule_all step_preserves_control_flow >> simp[]
QED

Theorem fmp_dyn_trace_revert:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  lookup_block pt.fdp_target.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  revert_forward_pair bb pt.fdp_target.vs_inst_idx last ==>
  EVERY (fmp_dyn_visit fr D pt)
    (o2FmpLoweringHandoffDefs$frame_visits []
      (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb pt.fdp_target))
Proof
  strip_tac >> irule fmp_dyn_trace_block_ind >>
  qexists_tac `\s. s.vs_current_bb = pt.fdp_target.vs_current_bb /\
    pt.fdp_target.vs_inst_idx <= s.vs_inst_idx /\ s.vs_inst_idx <= last` >>
  `pt.fdp_target.vs_inst_idx <= last` by fs[revert_forward_pair_def] >> simp[] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> conj_tac
      >- (drule_all step_preserves_control_flow >> simp[]) >>
      Cases_on `s.vs_inst_idx = last` >- gvs[revert_forward_pair_def, is_terminator_def] >>
      decide_tac) >>
  rpt strip_tac >> simp[fmp_dyn_visit_def] >>
  ntac 3 disj2_tac >> disj1_tac >> qexists_tac `last` >> simp[]
QED

Theorem fmp_dyn_trace_expansion_layout:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block pt.fdp_target.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  fmp_dyn_expansion fr pt xs /\
  TAKE (LENGTH xs) (DROP pt.fdp_target.vs_inst_idx bb.bb_instructions) = xs /\
  fmp_handoff_prefix fr bb pt.fdp_target (LENGTH xs) u c ==>
  ?pre. LENGTH pre = LENGTH xs /\ EVERY (fmp_dyn_visit fr D pt) pre /\
    o2FmpLoweringHandoffDefs$frame_visits []
      (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb pt.fdp_target) =
    pre ++ o2FmpLoweringHandoffDefs$frame_visits []
      (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb u) /\
    !j. j < LENGTH xs ==> ?s0.
      EL j pre = (([],d,(EL j xs).inst_id),fr.hfr_fn',EL j xs,
        s0 with vs_inst_idx := pt.fdp_target.vs_inst_idx + j) /\
      run_insts fuel fr.hfr_target (TAKE j xs) pt.fdp_target = OK s0
Proof
  strip_tac >>
  qpat_x_assum `fmp_handoff_prefix _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fmp_handoff_prefix_def]) >>
  qpat_x_assum `!k. fmp_target_run _ _ _ _ _ _` (qspec_then `fuel` mp_tac) >>
  simp[fmp_target_run_def] >> strip_tac >> fs[] >>
  rename1 `run_insts fuel fr.hfr_target xs pt.fdp_target = OK u0` >>
  mp_tac (Q.INST [`ctx` |-> `fr.hfr_target`, `fn` |-> `fr.hfr_fn'`, `p` |-> `[]`]
    fmp_dyn_trace_prefix) >>
  disch_then (qspecl_then [`LENGTH xs`, `pt.fdp_target`, `u0`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `pre` strip_assume_tac) >>
  `!j. j < LENGTH xs ==> ?s0.
       EL j pre = (([],d,(EL j xs).inst_id),fr.hfr_fn',EL j xs,
         s0 with vs_inst_idx := pt.fdp_target.vs_inst_idx + j) /\
       run_insts fuel fr.hfr_target (TAKE j xs) pt.fdp_target = OK s0` by
    (rpt strip_tac >>
     qpat_x_assum `!j. j < LENGTH xs ==> ?i u. _` (qspec_then `j` mp_tac) >> simp[] >>
     disch_then (qx_choosel_then [`i`, `s0`] strip_assume_tac) >>
     `EL j xs = i` by
       (qpat_assum `TAKE (LENGTH xs) _ = xs`
          (mp_tac o AP_TERM ``EL j : instruction list -> instruction``) >>
        `j < LENGTH (DROP pt.fdp_target.vs_inst_idx bb.bb_instructions)` by
          (simp[LENGTH_DROP] >> decide_tac) >>
        fs[EL_TAKE, EL_DROP, get_instruction_def]) >>
     `TAKE j xs = TAKE j (DROP pt.fdp_target.vs_inst_idx bb.bb_instructions)` by
       (qpat_x_assum `TAKE (LENGTH xs) _ = xs`
          (mp_tac o AP_TERM ``TAKE j : instruction list -> instruction list``) >>
        simp[TAKE_TAKE_T] >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
     qexists_tac `s0` >> simp[]) >>
  qexists_tac `pre` >> simp[EVERY_EL] >>
  reverse conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!j. j < LENGTH xs ==> ?s0. _` (qspec_then `j` mp_tac) >>
      simp[] >> disch_then (qx_choose_then `w` strip_assume_tac) >>
      qexists_tac `w` >> fs[ADD_COMM]) >>
  qx_gen_tac `j` >> strip_tac >>
  qpat_x_assum `!j. j < LENGTH xs ==> ?i u. _` (qspec_then `j` mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`i`, `s0`] strip_assume_tac) >>
  `TAKE j (DROP pt.fdp_target.vs_inst_idx bb.bb_instructions) = TAKE j xs` by
    (qpat_x_assum `TAKE (LENGTH xs) _ = xs`
       (mp_tac o AP_TERM ``TAKE j : instruction list -> instruction list``) >>
     simp[TAKE_TAKE_T] >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (TAKE j xs) /\
   EVERY (\i. i.inst_opcode <> INVOKE) (TAKE j xs)` by
    (`EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE) (TAKE j xs)` by
       (irule EVERY_TAKE >> metis_tac[]) >>
     pop_assum mp_tac >> simp[EVERY_MEM, FORALL_AND_THM]) >>
  `s0.vs_current_bb = pt.fdp_target.vs_current_bb` by
    (irule fmp_dyn_run_insts_label >> qexistsl_tac [`fr.hfr_target`, `fuel`, `TAKE j xs`] >> fs[]) >>
  simp[fmp_dyn_visit_def] >> disj2_tac >> disj1_tac >>
  qexists_tac `xs` >> simp[fmp_target_run_def] >> gen_tac >>
  qexists_tac `s0` >> simp[] >>
  metis_tac[fmp_dyn_run_insts_fuel]
QED

Theorem fmp_dyn_trace_expansion:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block pt.fdp_target.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  fmp_dyn_expansion fr pt xs /\
  TAKE (LENGTH xs) (DROP pt.fdp_target.vs_inst_idx bb.bb_instructions) = xs /\
  fmp_handoff_prefix fr bb pt.fdp_target (LENGTH xs) u c ==>
  ?pre. LENGTH pre = LENGTH xs /\ EVERY (fmp_dyn_visit fr D pt) pre /\
    o2FmpLoweringHandoffDefs$frame_visits []
      (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb pt.fdp_target) =
    pre ++ o2FmpLoweringHandoffDefs$frame_visits []
      (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb u)
Proof
  strip_tac >> drule_all fmp_dyn_trace_expansion_layout >> metis_tac[]
QED

Theorem fmp_dyn_trace_initial_fmp:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  get_instruction bb t.vs_inst_idx = SOME (mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]) /\
  (!k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name t 1 pt.fdp_target) /\
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target ==>
  ?v. fmp_dyn_visit fr D pt v /\
    o2FmpLoweringHandoffDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb t) =
    v :: o2FmpLoweringHandoffDefs$frame_visits []
           (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb pt.fdp_target)
Proof
  strip_tac >>
  qabbrev_tac `i = mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]` >>
  `~is_terminator i.inst_opcode` by simp[Abbr `i`, mk_inst_def, is_terminator_def] >>
  `TAKE 1 (DROP t.vs_inst_idx bb.bb_instructions) = [i]` by
    gvs[get_instruction_def, TAKE1_DROP] >>
  qpat_assum `!k. fmp_target_run _ _ _ _ _ _`
    (qspec_then `fuel` (strip_assume_tac o REWRITE_RULE [fmp_target_run_def])) >>
  gvs[run_insts_singleton] >>
  drule fmp_dyn_trace_block >>
  disch_then (qspecl_then [`[]`, `fuel`, `fr.hfr_fn'`, `d`, `fr.hfr_target`] SUBST1_TAC) >>
  simp[ADD1] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  fs[fmp_dyn_visit_def] >> metis_tac[]
QED

Theorem fmp_dyn_trace_blocks_ind:
  (!fuel d s bb u. P s /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     eval_phis s bb.bb_instructions = OK u ==>
     EVERY Q (o2FmpLoweringHandoffDefs$frame_visits p
       (trace_block p d fuel ctx fn bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))) /\
  (!fuel s bb u t. P s /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     eval_phis s bb.bb_instructions = OK u /\
     exec_block fuel ctx bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions) = OK t /\
     ~t.vs_halted ==> P t) ==>
  !fuel d s. P s ==>
    EVERY Q (o2FmpLoweringHandoffDefs$frame_visits p (trace_blocks p d fuel ctx fn s))
Proof
  strip_tac >> Induct >> simp[o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  REWRITE_TAC [GSYM o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  rpt strip_tac >> Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- simp[Once trace_defs, o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  rename1 `lookup_block _ _ = SOME bb` >> Cases_on `eval_phis s bb.bb_instructions` >>
  simp[Once trace_defs, o2FmpLoweringHandoffDefsTheory.frame_visits_def, FILTER_APPEND_DISTRIB] >>
  REWRITE_TAC [GSYM o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  rename1 `eval_phis s bb.bb_instructions = OK u` >>
  conj_tac >- metis_tac[] >>
  Cases_on `exec_block fuel ctx bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  simp[o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  REWRITE_TAC [GSYM o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  rename1 `exec_block _ _ _ _ = OK t` >> Cases_on `t.vs_halted` >>
  simp[o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  REWRITE_TAC [GSYM o2FmpLoweringHandoffDefsTheory.frame_visits_def] >> metis_tac[]
QED

Theorem fmp_dyn_trace_prefix_indices:
  k <= LENGTH vs /\ DROP k vs = pre ++ rest ==>
  k + LENGTH pre <= LENGTH vs /\ DROP (k + LENGTH pre) vs = rest /\
  !j. j < LENGTH pre ==> k + j < LENGTH vs /\ EL (k + j) vs = EL j pre
Proof
  strip_tac >>
  `LENGTH vs - k = LENGTH pre + LENGTH rest` by
    (qpat_assum `DROP k vs = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[]) >>
  conj_tac >- decide_tac >>
  conj_tac >- (qpat_assum `DROP k vs = _` (mp_tac o Q.AP_TERM `DROP (LENGTH pre)`) >>
              simp[DROP_DROP_T, DROP_LENGTH_APPEND, ADD_COMM]) >>
  rpt strip_tac >- decide_tac >>
  `j + k < LENGTH vs` by decide_tac >>
  qpat_assum `DROP k vs = _` (mp_tac o Q.AP_TERM `EL j`) >>
  simp[EL_DROP, EL_APPEND1, ADD_COMM]
QED

Theorem fmp_dyn_trace_blocks_entered:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK u /\
  t = u with vs_inst_idx := phi_prefix_length bb.bb_instructions ==>
  o2FmpLoweringHandoffDefs$frame_visits p (trace_blocks p d (SUC n) ctx fn s) =
    o2FmpLoweringHandoffDefs$frame_visits p (trace_block p (SUC d) n ctx fn bb t) ++
    (case exec_block n ctx bb t of
       OK w => if w.vs_halted then [] else
         o2FmpLoweringHandoffDefs$frame_visits p (trace_blocks p (SUC d) n ctx fn w)
     | _ => [])
Proof
  strip_tac >>
  qpat_x_assum `t = _ with vs_inst_idx := _` SUBST_ALL_TAC >>
  simp[Once trace_defs] >>
  Cases_on `exec_block n ctx bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  simp[o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  rename1 `exec_block _ _ _ _ = OK w` >> Cases_on `w.vs_halted` >> simp[]
QED

Theorem fmp_dyn_trace_blocks_first:
  o2FmpLoweringHandoffDefs$frame_visits p (trace_blocks p d fuel ctx fn s) <> [] ==>
  ?tphi ev inst. enters_block fn s tphi /\
    HD (o2FmpLoweringHandoffDefs$frame_visits p (trace_blocks p d fuel ctx fn s)) = (ev,fn,inst,tphi)
Proof
  Cases_on `fuel`
  >- simp[Once trace_defs, o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- simp[Once trace_defs, o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions` >>
  simp[Once trace_defs, o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  PURE_REWRITE_TAC [GSYM o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
  rename1 `eval_phis s bb.bb_instructions = OK u` >>
  qabbrev_tac `tphi = u with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `enters_block fn s tphi` by (simp[enters_block_def, Abbr `tphi`] >> metis_tac[]) >>
  Cases_on `get_instruction bb tphi.vs_inst_idx`
  >- (`!w. exec_block n ctx bb tphi <> OK w` by simp[Once exec_block_def] >>
      Cases_on `exec_block n ctx bb tphi` >>
      fs[Once trace_defs, o2FmpLoweringHandoffDefsTheory.frame_visits_def]) >>
  drule_then (qspecl_then [`p`,`n`,`fn`,`SUC d`,`ctx`] assume_tac) fmp_dyn_trace_block >>
  strip_tac >> qexistsl_tac [`tphi`,`(p,SUC d,x.inst_id)`,`x`] >>
  mp_tac (Q.INST [`t` |-> `tphi`, `bb` |-> `bb`, `u` |-> `u`]
    fmp_dyn_trace_blocks_entered) >>
  impl_tac >- simp[Abbr `tphi`] >>
  disch_then SUBST1_TAC >> simp[]
QED
