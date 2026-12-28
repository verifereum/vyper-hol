Theory loadElimFrameVisits
Ancestors
  o2DynRootsDefs dftGasFromListTraceDefs venomExecSemantics venomExecProofs
  venomInst venomState venomWf venomInstProps unitLabelMapIdentity list rich_list arithmetic
  contextCodegenRel o1PassLift dftGasFromListTracePrefix

Theorem le_frame_visits_append[local,simp]:
  frame_visits p (xs ++ ys) = frame_visits p xs ++ frame_visits p ys
Proof
  simp[frame_visits_def, FILTER_APPEND_DISTRIB]
QED

Theorem le_frame_visits_nil[local,simp]:
  frame_visits p [] = []
Proof
  simp[frame_visits_def]
QED

Theorem le_frame_visits_depth[local]:
  (!p d fuel ctx fn inst s q. LENGTH q <= LENGTH p ==>
    frame_visits q (trace_step p d fuel ctx fn inst s) = []) /\
  (!p d fuel ctx fn bb s q. LENGTH q < LENGTH p ==>
    frame_visits q (trace_block p d fuel ctx fn bb s) = []) /\
  (!p d fuel ctx fn s q. LENGTH q < LENGTH p ==>
    frame_visits q (trace_blocks p d fuel ctx fn s) = [])
Proof
  ho_match_mp_tac trace_defs_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  simp[Once trace_defs] >> BasicProvers.EVERY_CASE_TAC >>
  gvs[frame_visits_def, FILTER_APPEND_DISTRIB] >>
  Cases_on `p = q` >> gvs[]
QED

Theorem le_trace_block_frame_cons[local]:
  get_instruction bb s.vs_inst_idx = SOME inst ==>
  frame_visits p (trace_block p d fuel ctx fn bb s) =
    ((p,d,inst.inst_id),fn,inst,s) ::
    (case step_inst fuel ctx inst s of
       OK u =>
         if is_terminator inst.inst_opcode then []
         else frame_visits p (trace_block p d fuel ctx fn bb
                                (u with vs_inst_idx := SUC s.vs_inst_idx))
     | _ => [])
Proof
  strip_tac >> drule trace_block_visit >> simp[] >>
  disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[frame_visits_def, FILTER_APPEND_DISTRIB] >>
  simp[GSYM frame_visits_def] >>
  `frame_visits p (trace_step p d fuel ctx fn inst s) = []` by
    (irule (cj 1 le_frame_visits_depth) >> simp[]) >>
  Cases_on `step_inst fuel ctx inst s` >> simp[] >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[frame_visits_def]
QED

Theorem le_trace_frame_insts[local]:
  (!p d fuel ctx fn inst s.
    frame_visits p (trace_step p d fuel ctx fn inst s) = []) /\
  (!p d fuel ctx fn bb s e f i t.
    MEM (e,f,i,t) (frame_visits p (trace_block p d fuel ctx fn bb s)) ==>
    f = fn /\ MEM i bb.bb_instructions) /\
  (!p d fuel ctx fn s e f i t.
    MEM (e,f,i,t) (frame_visits p (trace_blocks p d fuel ctx fn s)) ==>
    f = fn /\ MEM i (fn_insts fn))
Proof
  ho_match_mp_tac trace_defs_ind >> rpt conj_tac
  >- (rpt strip_tac >> irule (cj 1 le_frame_visits_depth) >> simp[])
  >- (rpt gen_tac >> strip_tac >>
      Cases_on `get_instruction bb s.vs_inst_idx`
      >- (ONCE_REWRITE_TAC [cj 2 trace_defs] >> simp[]) >>
      drule le_trace_block_frame_cons >> disch_then (fn th => REWRITE_TAC [th]) >>
      BasicProvers.EVERY_CASE_TAC >> simp[] >> rpt strip_tac >> gvs[] >>
      fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM])
  >> rpt gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC [cj 3 trace_defs] >> BasicProvers.EVERY_CASE_TAC >>
  simp[] >> rpt strip_tac >> gvs[fn_insts_MEM] >>
  metis_tac[lookup_block_MEM]
QED

Theorem le_frame_visits_insts:
  MEM (e,f,i,t) (frame_visits [] (trace_function fuel ctx fn s)) ==>
  f = fn /\ MEM i (fn_insts fn)
Proof
  Cases_on `fn_entry_label fn` >> simp[trace_function_def] >>
  metis_tac[cj 3 le_trace_frame_insts]
QED

Theorem le_trace_block_frame_indices[local]:
  !n s vs.
  n = LENGTH bb.bb_instructions - s.vs_inst_idx /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  vs = frame_visits p (trace_block p d fuel ctx fn bb s) ==>
    LENGTH vs <= n /\
    (!j. j < LENGTH vs ==>
       ?v. EL j vs =
           ((p,d,(EL (s.vs_inst_idx + j) bb.bb_instructions).inst_id),fn,
            EL (s.vs_inst_idx + j) bb.bb_instructions,v) /\
           v.vs_current_bb = s.vs_current_bb /\ v.vs_inst_idx = s.vs_inst_idx + j)
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `vs = frame_visits _ _` SUBST_ALL_TAC >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions`
  >- (
    `get_instruction bb s.vs_inst_idx =
       SOME (EL s.vs_inst_idx bb.bb_instructions)` by simp[get_instruction_def] >>
    drule le_trace_block_frame_cons >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
    Cases_on `step_inst fuel ctx (EL s.vs_inst_idx bb.bb_instructions) s` >>
    simp[] >> BasicProvers.EVERY_CASE_TAC >> gvs[]
    >- (rename1 `step_inst _ _ _ _ = OK u` >>
    `u.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
    first_x_assum (qspec_then `LENGTH bb.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
    impl_tac >- decide_tac >>
    disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
    simp[] >> strip_tac >>
    fs[ADD_CLAUSES] >> Cases >> simp[ADD_CLAUSES] >> metis_tac[]) >>
    decide_tac) >>
  `trace_block p d fuel ctx fn bb s = []` by
    (simp[Once trace_defs, get_instruction_def] >> gvs[]) >>
  simp[frame_visits_def]
QED

Theorem le_trace_block_frame_complete[local]:
  !n s u.
  n = LENGTH bb.bb_instructions - s.vs_inst_idx /\
  bb_well_formed bb /\ exec_block fuel ctx bb s = OK u ==>
  LENGTH (frame_visits p (trace_block p d fuel ctx fn bb s)) = n
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_x_assum `exec_block _ _ _ _ = OK _` mp_tac >>
     simp[Once exec_block_def, get_instruction_def, AllCaseEqs()]) >>
  `get_instruction bb s.vs_inst_idx =
     SOME (EL s.vs_inst_idx bb.bb_instructions)` by simp[get_instruction_def] >>
  drule le_trace_block_frame_cons >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  qpat_x_assum `exec_block _ _ _ _ = OK _` mp_tac >>
  simp[Once exec_block_def] >>
  Cases_on `step_inst fuel ctx (EL s.vs_inst_idx bb.bb_instructions) s` >>
  simp[] >> rename1 `step_inst _ _ _ _ = OK t` >>
  Cases_on `is_terminator (EL s.vs_inst_idx bb.bb_instructions).inst_opcode`
  >- (simp[AllCaseEqs()] >> strip_tac >> fs[bb_well_formed_def] >>
      first_x_assum drule_all >> simp[] >> decide_tac) >>
  simp[] >> strip_tac >>
  `LENGTH bb.bb_instructions - SUC s.vs_inst_idx < n` by decide_tac >>
  first_x_assum drule >>
  disch_then (qspecl_then [`t with vs_inst_idx := SUC s.vs_inst_idx`, `u`] mp_tac) >>
  simp[] >> decide_tac
QED

Definition le_frame_block_def:
  le_frame_block p fn (bb, vs : list_visit list) <=>
    MEM bb fn.fn_blocks /\ vs <> [] /\
    phi_prefix_length bb.bb_instructions + LENGTH vs <= LENGTH bb.bb_instructions /\
    !j. j < LENGTH vs ==>
      ?d s.
        EL j vs =
          ((p,d,(EL (phi_prefix_length bb.bb_instructions + j)
                    bb.bb_instructions).inst_id),fn,
           EL (phi_prefix_length bb.bb_instructions + j) bb.bb_instructions,s) /\
        s.vs_current_bb = bb.bb_label /\
        s.vs_inst_idx = phi_prefix_length bb.bb_instructions + j
End

Theorem le_trace_block_frame_entry[local]:
  wf_function fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx = phi_prefix_length bb.bb_instructions ==>
  le_frame_block p fn (bb, frame_visits p (trace_block p d fuel ctx fn bb s))
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    metis_tac[wf_function_bb_well_formed, phi_prefix_length_lt_wf] >>
  `get_instruction bb s.vs_inst_idx =
      SOME (EL s.vs_inst_idx bb.bb_instructions)` by simp[get_instruction_def] >>
  `frame_visits p (trace_block p d fuel ctx fn bb s) <> []` by
    (imp_res_tac le_trace_block_frame_cons >> simp[]) >>
  qspecl_then [`LENGTH bb.bb_instructions - s.vs_inst_idx`, `s`,
                `frame_visits p (trace_block p d fuel ctx fn bb s)`] mp_tac
    le_trace_block_frame_indices >>
  simp[le_frame_block_def] >> strip_tac >>
  gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
  metis_tac[]
QED

Theorem le_trace_block_frame_successor[local]:
  bb_well_formed bb /\ MEM bb fn.fn_blocks /\
  s.vs_inst_idx <= LENGTH bb.bb_instructions /\ exec_block fuel ctx bb s = OK t ==>
  fn_cfg_edge fn bb.bb_label t.vs_current_bb
Proof
  strip_tac >> simp[fn_cfg_edge_def] >> qexists_tac `bb` >> simp[] >>
  irule exec_block_current_bb_in_succs >>
  conj_tac >- (gvs[bb_well_formed_def] >> rpt strip_tac >> res_tac >> decide_tac) >>
  gvs[bb_well_formed_def] >> metis_tac[]
QED

Theorem le_trace_blocks_frame_path:
  !fuel d s.
  wf_function fn ==>
  ?rows.
    frame_visits p (trace_blocks p d fuel ctx fn s) = FLAT (MAP SND rows) /\
    EVERY (le_frame_block p fn) rows /\
    is_fn_path fn (MAP (\r. (FST r).bb_label) rows) /\
    (rows <> [] ==> (FST (HD rows)).bb_label = s.vs_current_bb) /\
    (!j. SUC j < LENGTH rows ==>
       phi_prefix_length (FST (EL j rows)).bb_instructions +
       LENGTH (SND (EL j rows)) = LENGTH (FST (EL j rows)).bb_instructions)
Proof
  Induct >- (rpt strip_tac >> qexists_tac `[]` >>
             simp[frame_visits_def, is_fn_path_def]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (qexists_tac `[]` >> simp[Once trace_defs, frame_visits_def, is_fn_path_def]) >>
  rename1 `lookup_block _ _ = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions`
  >- (rename1 `eval_phis _ _ = OK u` >>
      qabbrev_tac `start = u with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
      `start.vs_current_bb = s.vs_current_bb` by
        (simp[Abbr`start`] >> metis_tac[eval_phis_preserves_current_bb]) >>
      `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\ bb_well_formed bb` by
        metis_tac[lookup_block_MEM, lookup_block_label, wf_function_bb_well_formed] >>
      qabbrev_tac `row = frame_visits p (trace_block p (SUC d) fuel ctx fn bb start)` >>
      `le_frame_block p fn (bb,row)` by
        (simp[Abbr`row`] >> irule le_trace_block_frame_entry >> simp[Abbr`start`]) >>
      drule_all trace_blocks_enter >> strip_tac >> gvs[] >>
      Cases_on `exec_block fuel ctx bb start` >> gvs[]
      >- (rename1 `exec_block _ _ _ _ = OK t` >>
          Cases_on `t.vs_halted` >> gvs[]
          >- (qexists_tac `[(bb,row)]` >> simp[is_fn_path_def, frame_visits_def]) >>
          first_x_assum (qspecl_then [`SUC d`, `t`] mp_tac) >> simp[] >> strip_tac >>
          `start.vs_inst_idx <= LENGTH bb.bb_instructions` by
            simp[Abbr`start`, phi_prefix_length_le] >>
          `phi_prefix_length bb.bb_instructions + LENGTH row = LENGTH bb.bb_instructions` by
            (`LENGTH row = LENGTH bb.bb_instructions - start.vs_inst_idx` by
               (simp[Abbr`row`] >> irule le_trace_block_frame_complete >> metis_tac[]) >>
             fs[Abbr`start`] >> decide_tac) >>
          `fn_cfg_edge fn bb.bb_label t.vs_current_bb` by
            metis_tac[le_trace_block_frame_successor] >>
          qexists_tac `(bb,row)::rows` >> simp[] >>
          conj_tac
          >- (Cases_on `rows` >> gvs[is_fn_path_def]) >>
          Cases >> simp[] >> metis_tac[]) >>
      qexists_tac `[(bb,row)]` >> simp[is_fn_path_def, frame_visits_def]) >>
  qexists_tac `[]` >> simp[Once trace_defs, frame_visits_def, is_fn_path_def]
QED

Theorem le_frame_visits_path:
  wf_function fn /\ fn_entry_label fn = SOME lbl ==>
  ?rows.
    frame_visits [] (trace_function fuel ctx fn s) = FLAT (MAP SND rows) /\
    EVERY (le_frame_block [] fn) rows /\
    is_fn_path fn (MAP (\r. (FST r).bb_label) rows) /\
    (rows <> [] ==> (FST (HD rows)).bb_label = lbl) /\
    (!j. SUC j < LENGTH rows ==>
       phi_prefix_length (FST (EL j rows)).bb_instructions +
       LENGTH (SND (EL j rows)) = LENGTH (FST (EL j rows)).bb_instructions)
Proof
  simp[trace_function_def] >> strip_tac >>
  drule le_trace_blocks_frame_path >>
  disch_then (qspecl_then [`[]`, `ctx`, `fuel`, `0`, `s with <|vs_current_bb := lbl;
                                                       vs_inst_idx := 0|>`] mp_tac) >>
  simp[]
QED

Theorem le_trace_block_frame_nonempty[local]:
  s.vs_inst_idx < LENGTH bb.bb_instructions ==>
  frame_visits p (trace_block p d fuel ctx fn bb s) <> []
Proof
  strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME (EL s.vs_inst_idx bb.bb_instructions)` by
    simp[get_instruction_def] >>
  drule le_trace_block_frame_cons >> simp[]
QED

Theorem le_trace_block_frame_step[local]:
  !n s j.
    n = LENGTH bb.bb_instructions - s.vs_inst_idx /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
    j < LENGTH (frame_visits p (trace_block p d fuel ctx fn bb s)) ==>
    ?e i u.
      EL j (frame_visits p (trace_block p d fuel ctx fn bb s)) = (e,fn,i,u) /\
      lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
      phi_prefix_length bb.bb_instructions <= u.vs_inst_idx /\
      u.vs_inst_idx < LENGTH bb.bb_instructions /\
      EL u.vs_inst_idx bb.bb_instructions = i /\
      (SUC j < LENGTH (frame_visits p (trace_block p d fuel ctx fn bb s)) ==>
       ?t e' i'.
         step_inst fuel ctx i u = OK t /\ ~is_terminator i.inst_opcode /\
         EL (SUC j) (frame_visits p (trace_block p d fuel ctx fn bb s)) =
           (e',fn,i',t with vs_inst_idx := SUC u.vs_inst_idx)) /\
      (!t. SUC j = LENGTH (frame_visits p (trace_block p d fuel ctx fn bb s)) /\
           exec_block fuel ctx bb s = OK t ==>
           step_inst fuel ctx i u = OK t /\ is_terminator i.inst_opcode /\ ~t.vs_halted)
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions`
  >- (
    qabbrev_tac `i = EL s.vs_inst_idx bb.bb_instructions` >>
    `get_instruction bb s.vs_inst_idx = SOME i` by simp[get_instruction_def, Abbr`i`] >>
    qpat_x_assum `j < LENGTH _` mp_tac >>
    drule le_trace_block_frame_cons >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
    strip_tac >> Cases_on `step_inst fuel ctx i s` >> gvs[]
    >- (
      rename1 `step_inst _ _ _ _ = OK t` >>
      Cases_on `is_terminator i.inst_opcode` >> gvs[]
      >- simp[Once exec_block_def, AllCaseEqs()] >>
      qabbrev_tac `u = t with vs_inst_idx := SUC s.vs_inst_idx` >>
      `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by
        (simp[Abbr`u`] >> metis_tac[step_preserves_control_flow]) >>
      `phi_prefix_length bb.bb_instructions <= u.vs_inst_idx /\
       LENGTH bb.bb_instructions - u.vs_inst_idx < LENGTH bb.bb_instructions - s.vs_inst_idx` by
        (simp[Abbr`u`] >> decide_tac) >>
      Cases_on `j` >> gvs[]
      >- (conj_tac
          >- (strip_tac >>
              Cases_on `get_instruction bb u.vs_inst_idx`
              >- (`trace_block p d fuel ctx fn bb u = []` by simp[Once trace_defs] >> gvs[]) >>
              qpat_x_assum `get_instruction bb u.vs_inst_idx = SOME _`
                (fn th => ONCE_REWRITE_TAC [MATCH_MP le_trace_block_frame_cons th]) >> simp[]) >>
          simp[Once exec_block_def] >> rpt strip_tac >>
          `u.vs_inst_idx < LENGTH bb.bb_instructions` by
            (qpat_x_assum `exec_block _ _ _ _ = OK _` mp_tac >>
             simp[Once exec_block_def, get_instruction_def, AllCaseEqs()]) >>
          metis_tac[le_trace_block_frame_nonempty])
      >- (
        rename1 `idx < LENGTH (frame_visits _ (trace_block _ _ _ _ _ _ u))` >>
        `exec_block fuel ctx bb s = exec_block fuel ctx bb u` by
          simp[Once exec_block_def, Abbr`u`] >>
        `LENGTH bb.bb_instructions - u.vs_inst_idx <
         LENGTH bb.bb_instructions - s.vs_inst_idx` by (simp[Abbr`u`] >> decide_tac) >>
        first_x_assum drule >>
        disch_then (qspecl_then [`u`, `idx`] mp_tac) >>
        simp[Abbr`u`])) >>
    gen_tac >> simp[Once exec_block_def]) >>
  `trace_block p d fuel ctx fn bb s = []` by
    simp[Once trace_defs, get_instruction_def] >>
  gvs[]
QED

Theorem le_trace_blocks_frame_head[local]:
  wf_function fn /\ vs = frame_visits p (trace_blocks p d fuel ctx fn s) /\ vs <> [] ==>
  ?e i u bb v.
    EL 0 vs = (e,fn,i,u) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    eval_phis s bb.bb_instructions = OK v /\
    u = v with vs_inst_idx := phi_prefix_length bb.bb_instructions
Proof
  Cases_on `fuel` >> Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >>
  simp[Once trace_defs, frame_visits_def] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions` >> simp[] >>
  rename1 `eval_phis _ _ = OK v` >>
  simp[GSYM frame_visits_def] >> rpt strip_tac >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions` by
    metis_tac[lookup_block_MEM, wf_function_bb_well_formed, phi_prefix_length_lt_wf] >>
  qabbrev_tac `u = v with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `get_instruction bb u.vs_inst_idx = SOME (EL u.vs_inst_idx bb.bb_instructions)` by
    simp[get_instruction_def, Abbr`u`] >>
  simp[le_frame_visits_append] >>
  drule le_trace_block_frame_cons >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[]
QED

Theorem le_trace_blocks_frame_steps[local]:
  !fuel d s vs j.
    wf_function fn /\ vs = frame_visits p (trace_blocks p d fuel ctx fn s) /\
    j < LENGTH vs ==>
    ?e i u bb.
      EL j vs = (e,fn,i,u) /\
      lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
      u.vs_inst_idx < LENGTH bb.bb_instructions /\
      EL u.vs_inst_idx bb.bb_instructions = i /\
      (SUC j < LENGTH vs ==>
       ?e' i' u' k t.
         EL (SUC j) vs = (e',fn,i',u') /\ step_inst k ctx i u = OK t /\
         ((~is_terminator i.inst_opcode /\
           u' = (t with vs_inst_idx := SUC u.vs_inst_idx) /\ ~block_entry_visit fn u') \/
          (is_terminator i.inst_opcode /\ ~t.vs_halted /\ enters_block fn t u' /\
           block_entry_visit fn u')))
Proof
  Induct >- simp[Once trace_defs, frame_visits_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (`trace_blocks p d (SUC fuel) ctx fn s = []` by simp[Once trace_defs] >> gvs[]) >>
  rename1 `lookup_block _ _ = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions`
  >- (
    rename1 `eval_phis _ _ = OK v` >>
    drule_all trace_blocks_enter >> strip_tac >>
    fs[le_frame_visits_append] >>
    qabbrev_tac `start = v with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
    qabbrev_tac `row = frame_visits p (trace_block p (SUC d) fuel ctx fn bb start)` >>
    qabbrev_tac `rest = frame_visits p
      (case exec_block fuel ctx bb start of
         OK t => if t.vs_halted then [] else trace_blocks p (SUC d) fuel ctx fn t
       | _ => [])` >>
    `lookup_block start.vs_current_bb fn.fn_blocks = SOME bb /\
     start.vs_inst_idx = phi_prefix_length bb.bb_instructions` by
      (simp[Abbr`start`] >> metis_tac[eval_phis_preserves_current_bb]) >>
    qpat_x_assum `vs = _` SUBST_ALL_TAC >>
    Cases_on `j < LENGTH row`
    >- (
      qspecl_then [`LENGTH bb.bb_instructions - start.vs_inst_idx`,`start`,`j`]
        mp_tac (Q.INST [`d` |-> `SUC d`] le_trace_block_frame_step) >>
      impl_tac >- simp[Abbr`row`] >>
      qpat_x_assum `Abbrev (row = _)`
        (fn th => PURE_ONCE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
      strip_tac >>
      qexistsl_tac [`e`,`u`,`bb`] >> simp[EL_APPEND_EQN] >>
      strip_tac >>
      Cases_on `SUC j < LENGTH row`
      >- (first_x_assum drule >> strip_tac >>
          qexistsl_tac [`e'`,`i'`,`t with vs_inst_idx := SUC u.vs_inst_idx`,`fuel`,`t`] >>
          `t.vs_current_bb = u.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
          simp[block_entry_visit_def]) >>
      `SUC j = LENGTH row /\ rest <> []` by (Cases_on `rest` >> fs[] >> decide_tac) >>
      Cases_on `exec_block fuel ctx bb start` >> gvs[Abbr`rest`] >>
      rename1 `exec_block _ _ _ _ = OK t` >>
      Cases_on `t.vs_halted` >> gvs[] >>
      mp_tac (Q.INST [`s` |-> `t`, `d` |-> `SUC d`,
        `vs` |-> `frame_visits p (trace_blocks p (SUC d) fuel ctx fn t)`]
        le_trace_blocks_frame_head) >>
      simp[] >> strip_tac >>
      rename1 `lookup_block t.vs_current_bb _ = SOME next` >>
      rename1 `eval_phis t next.bb_instructions = OK next_phi` >>
      rename1 `HD _ = (edge,fn,next_i,next_phi with vs_inst_idx := _)` >>
      `next_phi.vs_current_bb = t.vs_current_bb` by
        metis_tac[eval_phis_preserves_current_bb] >>
      qexistsl_tac [`edge`,`next_i`,
        `next_phi with vs_inst_idx := phi_prefix_length next.bb_instructions`,`fuel`,`t`] >>
      simp[enters_block_def, block_entry_visit_def] >>
      qexistsl_tac [`next`,`next_phi`] >> simp[]) >>
    Cases_on `exec_block fuel ctx bb start` >> gvs[Abbr`rest`] >>
    rename1 `exec_block _ _ _ _ = OK t` >>
    Cases_on `t.vs_halted` >> gvs[] >>
    first_x_assum (qspecl_then [`SUC d`,`t`,`j - LENGTH row`] mp_tac) >>
    impl_tac >- decide_tac >>
    `SUC j - LENGTH row = SUC (j - LENGTH row)` by decide_tac >>
    `SUC (j - LENGTH row) < LENGTH (frame_visits p (trace_blocks p (SUC d) fuel ctx fn t)) <=>
     SUC j < LENGTH row + LENGTH (frame_visits p (trace_blocks p (SUC d) fuel ctx fn t))` by
      decide_tac >>
    simp[EL_APPEND_EQN]) >>
  (`trace_blocks p d (SUC fuel) ctx fn s = []` by simp[Once trace_defs] >> gvs[])
QED

Theorem le_frame_visits_execution:
  wf_function fn /\ fn_entry_state fn s /\
  vs = frame_visits [] (trace_function fuel ctx fn s) ==>
  (vs <> [] ==> ?e i u. EL 0 vs = (e,fn,i,u) /\ enters_block fn s u) /\
  !j. j < LENGTH vs ==>
    ?e i u bb.
      EL j vs = (e,fn,i,u) /\
      lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
      u.vs_inst_idx < LENGTH bb.bb_instructions /\
      EL u.vs_inst_idx bb.bb_instructions = i /\
      (SUC j < LENGTH vs ==>
       ?e' i' u' k t.
         EL (SUC j) vs = (e',fn,i',u') /\ step_inst k ctx i u = OK t /\
         ((~is_terminator i.inst_opcode /\
           u' = (t with vs_inst_idx := SUC u.vs_inst_idx) /\ ~block_entry_visit fn u') \/
          (is_terminator i.inst_opcode /\ ~t.vs_halted /\ enters_block fn t u' /\
           block_entry_visit fn u')))
Proof
  strip_tac >>
  `s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0|> = s` by
    (gvs[fn_entry_state_def] >> simp[venom_state_component_equality]) >>
  fs[fn_entry_state_def, trace_function_def] >> gvs[] >>
  qabbrev_tac `visits = frame_visits [] (trace_blocks [] 0 fuel ctx fn s)` >>
  conj_tac
  >- (strip_tac >>
      mp_tac (Q.INST [`p` |-> `[]`, `d` |-> `0`, `vs` |-> `visits`]
        le_trace_blocks_frame_head) >>
      simp[enters_block_def, Abbr`visits`] >> metis_tac[]) >>
  rpt strip_tac >>
  qspecl_then [`fuel`,`0`,`s`,`visits`,`j`] mp_tac
    (Q.INST [`p` |-> `[]`] le_trace_blocks_frame_steps) >>
  simp[Abbr`visits`]
QED

(* A bound for the block also gives exact equality when the target
   returns OK, so a recursive trace starts after the same visits. *)
Theorem le_ctx_bisim_block_visits[local]:
  ctx_bisim C C' ==>
  !n s. n = LENGTH bb.bb_instructions - s.vs_inst_idx ==>
  ?bound. !fuel. bound <= fuel ==>
    frame_visits p (trace_block p d fuel' C' fn bb s) <<=
      frame_visits p (trace_block p d fuel C fn bb s) /\
    (!u. exec_block fuel' C' bb s = OK u ==>
      exec_block fuel C bb s = OK u /\
      frame_visits p (trace_block p d fuel' C' fn bb s) =
        frame_visits p (trace_block p d fuel C fn bb s))
Proof
  strip_tac >> completeInduct_on `n` >> rpt strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (qexists_tac `0` >> simp[Once trace_defs,IS_PREFIX] >>
      simp[Once exec_block_def]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  Cases_on `?t. step_inst fuel' C' i s = OK t`
  >- (pop_assum strip_assume_tac >>
      drule_then (mp_tac o cj 2) ctx_bisim_step_inst >>
      disch_then (qspecl_then [`fuel'`,`i`,`s`] mp_tac) >>
      impl_tac >- simp[terminates_not_error] >>
      disch_then (qx_choose_then `k` assume_tac) >>
      `step_inst k C i s = OK t` by
        (qpat_x_assum `step_result_rel _ _` mp_tac >>
         qpat_assum `step_inst fuel' C' i s = OK t` (fn th => REWRITE_TAC[th]) >>
         Cases_on `step_inst k C i s` >> simp[step_result_rel_def,frame_result_rel_def]) >>
      qpat_x_assum `!m. m < n ==> _`
        (qspec_then `LENGTH bb.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
      impl_tac >- fs[get_instruction_def,AllCaseEqs()] >>
      disch_then (qspec_then `t with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
      simp[] >> disch_then (qx_choose_then `rest` assume_tac) >>
      qexists_tac `k + rest` >> rpt gen_tac >> strip_tac >>
      `k <= fuel /\ rest <= fuel` by decide_tac >>
      `step_inst fuel C i s = OK t` by
        (mp_tac (Q.INST [`n` |-> `k`,`m` |-> `fuel`] step_inst_terminates_mono) >>
         simp[terminates_not_error]) >>
      qpat_x_assum `!fuel. rest <= fuel ==> _` (qspec_then `fuel` mp_tac) >>
      simp[] >> strip_tac >>
      qpat_assum `get_instruction bb s.vs_inst_idx = SOME i` (fn th =>
        PURE_REWRITE_TAC [MATCH_MP le_trace_block_frame_cons th]) >>
      pure_once_rewrite_tac [exec_block_def] >>
      Cases_on `is_terminator i.inst_opcode` >> simp[IS_PREFIX]) >>
  qexists_tac `0` >> gen_tac >> strip_tac >>
  qpat_assum `get_instruction bb s.vs_inst_idx = SOME i` (fn th =>
    PURE_REWRITE_TAC [MATCH_MP le_trace_block_frame_cons th]) >>
  pure_once_rewrite_tac [exec_block_def] >>
  Cases_on `step_inst fuel' C' i s` >> gvs[IS_PREFIX] >>
  Cases_on `step_inst fuel C i s` >> simp[IS_PREFIX] >>
  Cases_on `is_terminator i.inst_opcode` >> simp[]
QED

Theorem le_ctx_bisim_blocks_visits[local]:
  ctx_bisim C C' ==>
  !n p d fn s. ?fuel.
    frame_visits p (trace_blocks p d n C' fn s) <<=
    frame_visits p (trace_blocks p d fuel C fn s)
Proof
  strip_tac >> Induct
  >- (rpt gen_tac >> qexists_tac `0` >> simp[]) >>
  rpt gen_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (qexists_tac `0` >> simp[Once trace_defs,IS_PREFIX]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions`
  >- (rename1 `eval_phis s bb.bb_instructions = OK sp` >>
      qabbrev_tac `start = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
      mp_tac (Q.SPECL [`LENGTH bb.bb_instructions - start.vs_inst_idx`,`start`]
        (MATCH_MP (Q.INST [`fuel'` |-> `n`,`d` |-> `SUC d`] le_ctx_bisim_block_visits)
          (ASSUME ``ctx_bisim C C'``))) >>
      simp[] >> disch_then (qx_choose_then `bound` assume_tac) >>
      Cases_on `?t. exec_block n C' bb start = OK t /\ ~t.vs_halted`
      >- (pop_assum (qx_choose_then `t` strip_assume_tac) >>
          first_x_assum (qspecl_then [`p`,`SUC d`,`fn`,`t`]
            (qx_choose_then `tail` assume_tac)) >>
          qexists_tac `SUC (bound + tail)` >>
          qpat_x_assum `!fuel. bound <= fuel ==> _`
            (qspec_then `bound + tail` mp_tac) >> simp[] >> strip_tac >>
          `frame_visits p (trace_blocks p (SUC d) tail C fn t) <<=
           frame_visits p (trace_blocks p (SUC d) (bound + tail) C fn t)` by
            (mp_tac (Q.SPECL [`p`,`SUC d`,`tail`,`C`,`fn`,`t`,`bound + tail`] (cj 3 trace_prefix)) >>
             simp[] >> disch_then strip_assume_tac >> simp[]) >>
          pure_once_rewrite_tac [cj 3 trace_defs] >>
          qpat_assum `Abbrev (start = _)` (fn th =>
            simp[GSYM (PURE_REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
          metis_tac[IS_PREFIX_TRANS]) >>
      qexists_tac `SUC bound` >>
      qpat_x_assum `!fuel. bound <= fuel ==> _` (qspec_then `bound` mp_tac) >>
      simp[] >> strip_tac >>
      pure_once_rewrite_tac [cj 3 trace_defs] >>
      qpat_assum `Abbrev (start = _)` (fn th =>
        simp[GSYM (PURE_REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
      Cases_on `exec_block n C' bb start` >> gvs[] >>
      Cases_on `exec_block bound C bb start` >> simp[] >>
      rename1 `exec_block bound C bb start = OK post` >>
      Cases_on `post.vs_halted` >> simp[] >> metis_tac[IS_PREFIX_TRANS,IS_PREFIX_APPEND3]) >>
  qexists_tac `0` >> simp[Once trace_defs,IS_PREFIX]
QED

(* Two contexts whose functions have corresponding runs: a run of fn in C'
   makes, in its own frame, the first visits of some run of fn in C.  A step
   that continues reaches the same state in both (ctx_bisim_step_inst). *)
Theorem ctx_bisim_frame_visits_prefix:
  ctx_bisim C C' ==>
  !fn s fuel'. ?fuel.
    frame_visits [] (trace_function fuel' C' fn s) <<=
    frame_visits [] (trace_function fuel C fn s)
Proof
  strip_tac >> rpt gen_tac >>
  Cases_on `fn_entry_label fn`
  >- (qexists_tac `0` >> simp[trace_function_def]) >>
  simp[trace_function_def] >> metis_tac[le_ctx_bisim_blocks_visits]
QED
