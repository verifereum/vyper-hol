Theory loadElimFrameVisits
Ancestors
  o2DynRootsDefs dftGasFromListTraceDefs venomExecSemantics venomExecProofs
  venomInst venomState venomWf venomInstProps unitLabelMapIdentity list rich_list arithmetic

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

Theorem le_trace_blocks_frame_path[local]:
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
