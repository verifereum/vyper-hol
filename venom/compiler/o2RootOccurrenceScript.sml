Theory o2RootOccurrence
Ancestors
  loadElimOccurrence loadElimOccurrenceCoverage loadElimOccurrenceInversion
  loadElimNormalizeAvailability dfgDefs dfgAnalysisProps
  simplifyCfgWfssa venomWfProps venomWf venomInst venomInstProps venomState
  venomExecProps venomExecProofs simplifyCfgLabelProps
  list rich_list arithmetic

Theorem le_ssa_output_def:
  ssa_form fn /\ MEM gi (fn_insts fn) /\ MEM out gi.inst_outputs ==>
  dfg_get_def (dfg_build_function fn) out = SOME gi
Proof
  strip_tac >>
  drule_all dfg_build_function_defs_complete >> strip_tac >>
  drule dfg_build_function_correct >> strip_tac >>
  `inst' = gi` by
    (gvs[fn_insts_def, fn_insts_blocks_mem] >>
     metis_tac[ssa_form_output_unique]) >>
  gvs[]
QED

Theorem le_route_phi_split:
  !es. MEM lbl (le_occ_route es) ==>
  ?before after bb u v.
    es = before ++ [PhiOcc bb u v] ++ after /\ bb.bb_label = lbl
Proof
  Induct >- simp[le_occ_route_def] >> Cases_on `h` >>
  simp[le_occ_route_def] >> metis_tac[APPEND, APPEND_ASSOC]
QED

Theorem le_active_terminator_end:
  wf_function fn /\ active_inst fn i s /\ is_terminator i.inst_opcode ==>
  ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = i /\
    SUC s.vs_inst_idx = LENGTH bb.bb_instructions
Proof
  strip_tac >> drule_all le_active_inst_lookup >> strip_tac >>
  qexists `bb` >> simp[] >>
  `bb_well_formed bb` by
    metis_tac[wf_function_bb_well_formed, lookup_block_MEM] >>
  gvs[bb_well_formed_def] >> metis_tac[]
QED

Theorem le_occ_interval_route:
  !C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
  wf_function fn /\ fn_inst_wf fn ==>
  !pre e suffix. es = pre ++ e::suffix ==>
    is_fn_path fn ((le_occ_pre e).vs_current_bb :: le_occ_route suffix) /\
    LAST ((le_occ_pre e).vs_current_bb :: le_occ_route suffix) = s.vs_current_bb
Proof
  ho_match_mp_tac le_occ_prefix_strongind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
      Cases_on `pre` >> simp[] >> strip_tac >> gvs[] >>
      drule eval_phis_preserves_current_bb >>
      simp[le_occ_pre_def, le_occ_route_def, is_fn_path_def])
  >- (rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
      simp[APPEND_EQ_APPEND] >> strip_tac
      >- (Cases_on `l` >> gvs[]
          >- (drule step_preserves_control_flow >>
              simp[le_occ_pre_def, is_fn_path_def, le_occ_route_def]) >>
          first_x_assum (qspecl_then [`pre`, `e`, `t`] mp_tac) >>
          simp[] >> strip_tac >>
          `u.vs_current_bb = s.vs_current_bb` by
            metis_tac[step_preserves_control_flow] >>
          simp[le_occ_route_append, le_occ_route_def]) >>
      Cases_on `l` >> gvs[] >>
      drule step_preserves_control_flow >> simp[le_occ_pre_def, is_fn_path_def,
        le_occ_route_def]) >>
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
  `active_inst fn i s` by metis_tac[le_occ_prefix_active] >>
  `fn_cfg_edge fn s.vs_current_bb u.vs_current_bb` by
    metis_tac[le_active_terminator_edge, lookup_block_label] >>
  `next.bb_label = u.vs_current_bb /\ p.vs_current_bb = u.vs_current_bb` by
    metis_tac[lookup_block_label, eval_phis_preserves_current_bb] >>
  simp[APPEND_EQ_APPEND] >> strip_tac
  >- (Cases_on `l` >> gvs[]
      >- simp[le_occ_pre_def, le_occ_route_def, is_fn_path_def] >>
      first_x_assum (qspecl_then [`pre`, `e`, `t`] mp_tac) >>
      simp[] >> strip_tac >>
      simp[le_occ_route_append, le_occ_route_def] >>
      pure_rewrite_tac[GSYM SNOC_APPEND, GSYM SNOC_CONS] >>
      conj_tac >- (rewrite_tac[SNOC_APPEND] >> irule is_fn_path_snoc >> simp[]) >>
      pure_rewrite_tac[LAST_SNOC] >> simp[]) >>
  Cases_on `l` >> gvs[]
  >- simp[le_occ_pre_def, le_occ_route_def, is_fn_path_def] >>
  Cases_on `t` >> gvs[] >>
  simp[le_occ_pre_def, le_occ_route_def, is_fn_path_def]
QED

(* Coverage after the selected event, never in its discarded prefix. *)
Theorem le_occ_interval_initial_coverage:
  !C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
  wf_function fn /\ fn_inst_wf fn ==>
  !pre e suffix bb j v.
    es = pre ++ e::suffix /\
    lookup_block (le_occ_pre e).vs_current_bb fn.fn_blocks = SOME bb /\
    (case e of StepOcc eb n fuel u t => n < j
             | PhiOcc eb u p => phi_prefix_length bb.bb_instructions <= j) /\
    j < LENGTH bb.bb_instructions /\
    (le_occ_route suffix = [] ==> j < s.vs_inst_idx) /\
    MEM v (EL j bb.bb_instructions).inst_outputs ==>
    le_occ_wrote suffix v
Proof
  ho_match_mp_tac le_occ_prefix_strongind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
      Cases_on `pre` >> simp[] >> strip_tac >>
      gvs[le_occ_pre_def, le_occ_route_def, le_occ_wrote_def])
  >- (rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
      simp[APPEND_EQ_APPEND] >> strip_tac
      >- (Cases_on `l` >> gvs[]
          >- (gvs[le_occ_route_def] >> decide_tac) >>
          Cases_on `le_occ_route t = [] /\ ~(j < s.vs_inst_idx)`
          >- (`(le_occ_pre e).vs_current_bb = s.vs_current_bb` by
                (drule le_occ_interval_route >> simp[] >>
                 disch_then (qspecl_then [`pre`, `e`, `t`] mp_tac) >>
                 gvs[le_occ_route_def]) >>
              gvs[le_occ_route_append, le_occ_route_def] >>
              `j = s.vs_inst_idx` by decide_tac >>
              gvs[le_occ_wrote_def, le_occ_writes_def]) >>
          metis_tac[]) >>
      Cases_on `l` >> gvs[] >>
      gvs[le_occ_route_def] >> decide_tac) >>
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
  `active_inst fn (EL s.vs_inst_idx bb.bb_instructions) s` by
    metis_tac[le_occ_prefix_active] >>
  `SUC s.vs_inst_idx = LENGTH bb.bb_instructions` by
    (gvs[] >> drule_all le_active_terminator_end >> strip_tac >> gvs[]) >>
  simp[APPEND_EQ_APPEND] >> strip_tac
  >- (Cases_on `l` >> gvs[]
      >- (gvs[le_occ_pre_def, le_occ_route_def] >> decide_tac) >>
      Cases_on `le_occ_route t = [] /\ ~(j < s.vs_inst_idx)`
      >- (`(le_occ_pre e).vs_current_bb = s.vs_current_bb` by
            (drule le_occ_interval_route >> simp[] >>
             disch_then (qspecl_then [`pre`, `e`, `t`] mp_tac) >>
             gvs[le_occ_route_def]) >>
          gvs[] >> `j = s.vs_inst_idx` by decide_tac >> gvs[] >>
          simp[le_occ_wrote_def] >> disj2_tac >>
          qexists_tac `StepOcc bb s.vs_inst_idx k s u` >>
          simp[le_occ_writes_def]) >>
      metis_tac[]) >>
  Cases_on `l` >> gvs[]
  >- gvs[le_occ_pre_def] >>
  Cases_on `t` >> gvs[le_occ_pre_def, le_occ_route_def] >>
  metis_tac[eval_phis_preserves_current_bb]
QED

(* A later visit includes the selected PHI batch itself.  The tail coverage
   theorem handles body instructions, even when that visit is re-entered. *)
Theorem le_occ_interval_phi_coverage:
  wf_function fn /\ fn_inst_wf fn /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\
  j < LENGTH bb.bb_instructions /\
  (le_occ_route suffix = [] ==> j < s.vs_inst_idx) /\
  MEM v (EL j bb.bb_instructions).inst_outputs ==>
  le_occ_wrote (PhiOcc bb u p :: suffix) v
Proof
  rpt strip_tac >>
  Cases_on `j < phi_prefix_length bb.bb_instructions`
  >- (simp[le_occ_wrote_def] >> qexists_tac `PhiOcc bb u p` >>
      simp[le_occ_writes_def] >> irule le_phi_prefix_outputs >> qexists_tac `j` >> simp[]) >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[le_occ_prefix_phi_semantics] >>
  `le_occ_wrote suffix v` by
    (drule le_occ_interval_initial_coverage >> simp[] >>
     disch_then irule >>
     qexistsl_tac [`bb`, `PhiOcc bb u p`, `j`, `pre`] >>
     simp[le_occ_pre_def]) >>
  gvs[le_occ_wrote_def] >> metis_tac[]
QED

Theorem le_occ_interval_later_phi_coverage:
  wf_function fn /\ fn_inst_wf fn /\
  le_occ_prefix C fn s0
    (pre ++ e :: (middle ++ PhiOcc bb u p :: tail)) i s /\
  j < LENGTH bb.bb_instructions /\
  (le_occ_route tail = [] ==> j < s.vs_inst_idx) /\
  MEM v (EL j bb.bb_instructions).inst_outputs ==>
  le_occ_wrote (middle ++ PhiOcc bb u p :: tail) v
Proof
  rpt strip_tac >>
  `le_occ_prefix C fn s0 ((pre ++ e::middle) ++ PhiOcc bb u p :: tail) i s` by
    (pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> asm_rewrite_tac[]) >>
  drule_all le_occ_interval_phi_coverage >>
  simp[]
QED

Theorem le_first_arrival_no_earlier_dominance:
  is_fn_path fn (pre ++ [db.bb_label]) /\
  fn_entry_label fn = SOME (HD (pre ++ [db.bb_label])) /\
  ~MEM db.bb_label pre /\ MEM gb.bb_label pre ==>
  ~fn_dominates fn db.bb_label gb.bb_label
Proof
  strip_tac >> strip_tac >>
  `is_fn_path fn pre` by
    (irule le_path_append_prefix >> qexists `[db.bb_label]` >> simp[]) >>
  drule_all le_path_member_prefix >> strip_tac >>
  `HD (pre' ++ [gb.bb_label]) = HD (pre ++ [db.bb_label])` by
    (gvs[] >> Cases_on `pre'` >> simp[]) >>
  `MEM db.bb_label (pre' ++ [gb.bb_label])` by
    (qpat_x_assum `fn_dominates _ _ _` mp_tac >>
     simp[fn_dominates_def] >> strip_tac >> first_x_assum irule >> simp[]) >>
  gvs[MEM_APPEND]
QED

Theorem le_path_splice:
  !pre a tail. is_fn_path fn (pre ++ [a]) /\
    is_fn_path fn (a::tail) ==> is_fn_path fn (pre ++ a::tail)
Proof
  Induct >> simp[] >> Cases_on `pre` >> simp[is_fn_path_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem le_dominating_separator:
  fn_dominates fn a d /\ fn_dominates fn d b /\ a <> d /\
  is_fn_path fn (a::tail) /\ LAST (a::tail) = b ==>
  MEM d (a::tail)
Proof
  strip_tac >>
  `fn_reachable fn a` by metis_tac[fn_dominates_dom_reachable] >>
  fs[fn_reachable_def] >> drule rtc_to_fn_path >> strip_tac >>
  drule_all is_fn_path_first_arrival >> strip_tac >>
  `fn_entry_label fn = SOME (HD (pre ++ [a]))` by metis_tac[] >>
  `~MEM d pre` by
    (`?db gb. db.bb_label = a /\ gb.bb_label = d` by
       (qexistsl [`<|bb_label := a; bb_instructions := []|>`,
                  `<|bb_label := d; bb_instructions := []|>`] >> simp[]) >>
     metis_tac[le_first_arrival_no_earlier_dominance]) >>
  `is_fn_path fn (pre ++ a::tail)` by metis_tac[le_path_splice] >>
  `HD (pre ++ a::tail) = HD (pre ++ [a])` by
    (Cases_on `pre` >> simp[]) >>
  `LAST (pre ++ a::tail) = b` by
    (pure_rewrite_tac[listTheory.LAST_APPEND_CONS] >> asm_rewrite_tac[]) >>
  `MEM d (pre ++ a::tail)` by
    (qpat_x_assum `fn_dominates fn d b` mp_tac >>
     rewrite_tac[fn_dominates_def] >> strip_tac >>
     first_x_assum (qspec_then `pre ++ a::tail` mp_tac) >> simp[] >> gvs[]) >>
  gvs[MEM_APPEND]
QED

Theorem le_path_drop:
  !path r. is_fn_path fn path ==> is_fn_path fn (DROP r path)
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `r` >> simp[] >>
  Cases_on `path` >> gvs[is_fn_path_def]
QED

Theorem le_splice_arrival:
  is_fn_path fn labels /\ fn_entry_label fn = SOME (HD labels) /\
  r <= q /\ q < LENGTH labels ==>
  ?pre.
    is_fn_path fn (pre ++ [EL r labels]) /\
    fn_entry_label fn = SOME (HD (pre ++ [EL r labels])) /\
    ~MEM (EL r labels) pre /\
    is_fn_path fn (pre ++ DROP r (TAKE (SUC q) labels)) /\
    fn_entry_label fn = SOME (HD (pre ++ DROP r (TAKE (SUC q) labels))) /\
    LAST (pre ++ DROP r (TAKE (SUC q) labels)) = EL q labels
Proof
  strip_tac >>
  `r < LENGTH labels` by decide_tac >>
  drule is_fn_path_prefix_at >> disch_then (qspec_then `r` mp_tac) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`b` |-> `EL r labels`]
    (Q.SPEC `TAKE (SUC r) labels` is_fn_path_first_arrival)) >>
  simp[] >> strip_tac >>
  qexists_tac `pre` >> simp[] >>
  `r < LENGTH (TAKE (SUC q) labels)` by simp[LENGTH_TAKE] >>
  `DROP r (TAKE (SUC q) labels) =
    EL r labels :: DROP (SUC r) (TAKE (SUC q) labels)` by
    (drule DROP_EL_CONS >> simp[ADD1, EL_TAKE]) >>
  `is_fn_path fn (DROP r (TAKE (SUC q) labels))` by
    simp[le_path_drop, is_fn_path_take] >>
  conj_tac >- metis_tac[le_path_splice] >>
  conj_tac >- (Cases_on `pre` >> gvs[]) >>
  qpat_x_assum `DROP _ _ = _::_` kall_tac >>
  qabbrev_tac `route = DROP r (TAKE (SUC q) labels)` >>
  `LENGTH route = SUC (q - r)` by
    (simp[Abbr`route`, LENGTH_TAKE] >> decide_tac) >>
  `route <> []` by
    (strip_tac >> qpat_x_assum `LENGTH route = _` mp_tac >> simp[]) >>
  simp[LAST_APPEND_NOT_NIL] >>
  drule LAST_EL >> simp[] >> disch_then SUBST1_TAC >>
  `q - r + r = q` by decide_tac >>
  simp[Abbr`route`, EL_DROP, EL_TAKE]
QED
