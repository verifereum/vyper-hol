Theory rangeIterationProofs
Ancestors
  rangeAnalysisDefs cfgAnalysisProps cfgDefs venomInst venomWf dfAnalyzeDefs dfAnalyzeWidenDefs
  finite_map list rich_list While dfAnalyzeProofs dfOverwriteProofs
  venomExecProofs venomExecSemantics rangeEvalDefs
Libs
  pairLib

(* A visited block not on the worklist has the recorded results of a
   visit whose incoming edge states agree with the current boundary map. *)
Definition range_fixpoint_P_def:
  range_fixpoint_P fn wl st ⇔
    (∀lbl. (df_widen_visits st lbl = 0 ⇔
            df_widen_boundary NONE st lbl = NONE)) ∧
    (∀lbl. fn_entry_label fn = SOME lbl ⇒
           df_widen_visits st lbl ≠ 0 ∨ MEM lbl wl) ∧
    (∀p lbl. df_widen_visits st p ≠ 0 ∧
             MEM lbl (cfg_succs_of (cfg_analyze fn) p) ⇒
             df_widen_visits st lbl ≠ 0 ∨ MEM lbl wl) ∧
    (∀lbl. df_widen_visits st lbl ≠ 0 ∧ ¬MEM lbl wl ⇒
      ∃before.
        let after = range_visit (cfg_analyze fn) (dfg_build_function fn)
                                fn.fn_blocks lbl before in
          df_widen_entry NONE st lbl = df_widen_entry NONE after lbl ∧
          df_widen_boundary NONE st lbl = df_widen_boundary NONE after lbl ∧
          (∀i. df_widen_at NONE st lbl i = df_widen_at NONE after lbl i) ∧
          (∀p. MEM p (cfg_preds_of (cfg_analyze fn) lbl) ⇒
               df_widen_boundary NONE st p = df_widen_boundary NONE before p))
End

Triviality fold_forward_other:
  ∀instrs transfer lbl idx acc im p i.
    p ≠ lbl ⇒
    FLOOKUP (SND (df_fold_forward transfer lbl instrs idx acc im)) (p,i) =
    FLOOKUP im (p,i)
Proof
  Induct >> simp[df_fold_forward_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >> first_x_assum drule >>
  disch_then (qspecl_then [`transfer`, `idx + 1`,
    `transfer h acc`, `im |+ ((lbl,idx),acc)`, `i`] mp_tac) >>
  simp[FLOOKUP_UPDATE]
QED

Triviality foldl_slots_lookup:
  ∀is (im : (string # num, 'a) fmap) lbl v p i.
    FLOOKUP (FOLDL (λm j. m |+ ((lbl,j),v)) im is) (p,i) =
    if p = lbl ∧ MEM i is then SOME v else FLOOKUP im (p,i)
Proof
  Induct >> simp[] >> rpt gen_tac >>
  rw[FLOOKUP_UPDATE] >> metis_tac[]
QED

Triviality fold_forward_range_some:
  ∀instrs ctx lbl idx rs im.
    IS_SOME (FST (df_fold_forward (range_transfer_opt ctx)
      lbl instrs idx (SOME rs) im))
Proof
  Induct >> simp[df_fold_forward_def, range_transfer_opt_def]
QED

Triviality range_visit_self:
  ∀cfg dfg bbs lbl st.
    df_widen_visits (range_visit cfg dfg bbs lbl st) lbl =
      df_widen_visits st lbl + 1 ∧
    df_widen_boundary NONE (range_visit cfg dfg bbs lbl st) lbl ≠ NONE
Proof
  rpt gen_tac >> simp[range_visit_def] >>
  pairarg_tac >> simp[df_widen_visits_def, df_widen_boundary_def, FLOOKUP_UPDATE] >>
  Cases_on `fv` >> fs[] >>
  metis_tac[fold_forward_range_some, pairTheory.FST, optionTheory.IS_SOME_DEF]
QED

Triviality range_visit_other:
  ∀cfg dfg bbs lbl st p.
    p ≠ lbl ⇒
    df_widen_visits (range_visit cfg dfg bbs lbl st) p = df_widen_visits st p ∧
    df_widen_entry NONE (range_visit cfg dfg bbs lbl st) p = df_widen_entry NONE st p ∧
    df_widen_boundary NONE (range_visit cfg dfg bbs lbl st) p = df_widen_boundary NONE st p ∧
    (∀i. df_widen_at NONE (range_visit cfg dfg bbs lbl st) p i = df_widen_at NONE st p i)
Proof
  rpt strip_tac >>
  simp[range_visit_def] >>
  pairarg_tac >>
  simp[df_widen_visits_def, df_widen_entry_def, df_widen_boundary_def,
       df_widen_at_def, FLOOKUP_UPDATE, foldl_slots_lookup] >>
  `FLOOKUP im (p,i) = FLOOKUP st.dws_inst (p,i)` by
    metis_tac[fold_forward_other, pairTheory.SND] >>
  simp[]
QED

Triviality range_enqueue_mem:
  ∀succs q lbl. MEM lbl (range_enqueue q succs) ⇔ MEM lbl q ∨ MEM lbl succs
Proof
  simp[range_enqueue_def] >>
  Induct >> simp[] >> rpt gen_tac >>
  IF_CASES_TAC >> simp[] >> metis_tac[]
QED

Triviality range_visit_preserves:
  ∀fn lbl wl st q next.
    next = range_visit (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks lbl st ∧
    range_fixpoint_P fn (lbl :: wl) st ∧
    (∀x. MEM x wl ⇒ MEM x q) ∧
    (df_widen_boundary NONE next lbl ≠ df_widen_boundary NONE st lbl ⇒
      ∀x. MEM x (cfg_succs_of (cfg_analyze fn) lbl) ⇒ MEM x q) ⇒
    range_fixpoint_P fn q next
Proof
  rpt gen_tac >> strip_tac >>
  `df_widen_visits next lbl = df_widen_visits st lbl + 1 ∧
   df_widen_boundary NONE next lbl ≠ NONE` by
    fs[range_visit_self] >>
  `∀p. p ≠ lbl ⇒
     df_widen_visits next p = df_widen_visits st p ∧
     df_widen_entry NONE next p = df_widen_entry NONE st p ∧
     df_widen_boundary NONE next p = df_widen_boundary NONE st p ∧
     (∀i. df_widen_at NONE next p i = df_widen_at NONE st p i)` by
    metis_tac[range_visit_other] >>
  qpat_x_assum `range_fixpoint_P _ _ _`
    (strip_assume_tac o REWRITE_RULE [range_fixpoint_P_def]) >>
  `∀x. df_widen_visits st x ≠ 0 ⇒ df_widen_visits next x ≠ 0` by
    (gen_tac >> Cases_on `x = lbl` >- simp[range_visit_self] >> metis_tac[]) >>
  `∀x. MEM x (lbl :: wl) ⇒ df_widen_visits next x ≠ 0 ∨ MEM x q` by
    (gen_tac >> Cases_on `x = lbl` >- gvs[range_visit_self] >> fs[] >> metis_tac[]) >>
  `∀dst pred. ¬MEM dst q ∧ MEM pred (cfg_preds_of (cfg_analyze fn) dst) ⇒
     df_widen_boundary NONE next pred = df_widen_boundary NONE st pred` by
    (rpt strip_tac >> Cases_on `pred = lbl` >>
     metis_tac[cfg_edge_symmetry_uncond]) >>
  PURE_REWRITE_TAC[range_fixpoint_P_def] >>
  rpt conj_tac
  >- (gen_tac >> Cases_on `lbl' = lbl` >- gvs[range_visit_self] >> metis_tac[])
  >- metis_tac[]
  >- (rpt strip_tac >> Cases_on `p = lbl`
      >- (Cases_on `df_widen_boundary NONE next lbl =
                    df_widen_boundary NONE st lbl` >>
          metis_tac[]) >>
      metis_tac[])
  >> rpt strip_tac >>
  Cases_on `lbl' = lbl`
  >- (qexists_tac `st` >> fs[] >> metis_tac[])
  >> `df_widen_visits st lbl' ≠ 0 ∧ ¬MEM lbl' (lbl :: wl)` by
    (conj_tac >> fs[] >> metis_tac[]) >>
  qpat_x_assum `∀x. df_widen_visits st x ≠ 0 ∧ ¬MEM x (lbl :: wl) ⇒ _`
    (qspec_then `lbl'` mp_tac) >>
  impl_tac >- simp[] >>
  simp_tac std_ss [LET_THM] >> strip_tac >>
  qexists_tac `before` >>
  simp_tac std_ss [LET_THM] >> metis_tac[]
QED

Triviality range_step_preserves:
  ∀fn wl st.
    range_fixpoint_P fn wl st ∧ wl ≠ [] ⇒
    range_fixpoint_P fn
      (FST (range_step (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks (wl,st)))
      (SND (range_step (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks (wl,st)))
Proof
  gen_tac >> Cases >> simp[range_step_def] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[] >>
  irule range_visit_preserves >>
  qexistsl_tac [`h`, `st`, `t`] >>
  simp[range_enqueue_mem]
QED

Triviality range_worklist_final:
  ∀fn lbl st0 wl st.
    range_fixpoint_P fn [lbl] st0 ∧
    OWHILE (λ(wl,st). wl ≠ [])
      (range_step (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks)
      ([lbl], st0) = SOME (wl,st) ⇒
    wl = [] ∧ range_fixpoint_P fn wl st
Proof
  rpt strip_tac
  >- (drule WhileTheory.OWHILE_ENDCOND >> simp[]) >>
  mp_tac (WhileTheory.OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:string list # range_state option df_widen_state``]
    |> Q.INST [`P` |-> `λ(wl,st). range_fixpoint_P fn wl st`]) >>
  disch_then (qspecl_then [
    `λ(wl,st). wl ≠ []`,
    `range_step (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks`,
    `([lbl],st0)`] mp_tac) >>
  simp[] >> impl_tac
  >- (Cases >> simp[] >> rpt strip_tac >>
      drule_all range_step_preserves >>
      Cases_on `range_step (cfg_analyze fn) (dfg_build_function fn)
                  fn.fn_blocks (q,r)` >> simp[]) >>
  simp[]
QED

Triviality range_iteration_final:
  ∀fn. range_analyze fn = range_unknown fn ∨ range_fixpoint_P fn [] (range_analyze fn)
Proof
  gen_tac >>
  simp[range_analyze_def] >>
  Cases_on `fn_entry_label fn`
  >- simp[range_fixpoint_P_def, df_widen_visits_def, df_widen_boundary_def,
          FLOOKUP_EMPTY] >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `OWHILE _ _ ([x],st0)` >>
  Cases_on `OWHILE (λ(wl,st). wl ≠ [])
      (range_step (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks)
      ([x],st0)` >> simp[] >>
  rename1 `SOME result` >> PairCases_on `result` >>
  simp[] >>
  `range_fixpoint_P fn [x] st0` by
    simp[Abbr `st0`, range_fixpoint_P_def, df_widen_visits_def,
         df_widen_boundary_def, FLOOKUP_EMPTY] >>
  drule_all range_worklist_final >>
  strip_tac >> gvs[]
QED

Triviality range_visited_path:
  ∀cfg st.
    (∀p lbl. df_widen_visits st p ≠ 0 ∧ MEM lbl (cfg_succs_of cfg p) ⇒
             df_widen_visits st lbl ≠ 0) ⇒
    ∀a b. cfg_path cfg a b ⇒ df_widen_visits st a ≠ 0 ⇒ df_widen_visits st b ≠ 0
Proof
  rpt gen_tac >> strip_tac >>
  simp[cfg_path_def] >>
  ho_match_mp_tac relationTheory.RTC_INDUCT >>
  simp[] >> metis_tac[]
QED

Triviality range_final_visits:
  ∀fn lbl st. wf_function fn ∧ MEM lbl (cfg_analyze fn).cfg_dfs_pre ∧
    range_fixpoint_P fn [] st ⇒ df_widen_visits st lbl ≠ 0
Proof
  rpt strip_tac >>
  Cases_on `entry_block fn`
  >- fs[entry_block_def, wf_function_def, fn_has_entry_def, NULL_EQ] >>
  rename1 `entry_block fn = SOME bb` >>
  `cfg_reachable_of (cfg_analyze fn) lbl` by
    (mp_tac (Q.SPEC `fn` cfg_analyze_reachable_sets) >> simp[] >>
     strip_tac >>
     `set (cfg_analyze fn).cfg_dfs_pre =
      {l | cfg_reachable_of (cfg_analyze fn) l}` by metis_tac[] >>
     pop_assum (mp_tac o AP_TERM ``λs:string -> bool. (lbl:string) IN s``) >> simp[]) >>
  `cfg_path (cfg_analyze fn) bb.bb_label lbl` by
    metis_tac[cfg_analyze_semantic_reachability] >>
  fs[range_fixpoint_P_def, fn_entry_label_def] >>
  metis_tac[range_visited_path]
QED

(* On termination, each reachable block has the facts of a settled visit.
   The alternative state is the all-unknown fallback. *)
Triviality range_settled_visit:
  ∀fn lbl. wf_function fn ∧ MEM lbl (cfg_analyze fn).cfg_dfs_pre ⇒
    range_analyze fn = range_unknown fn ∨
    ∃before.
      df_widen_entry NONE (range_analyze fn) lbl =
        df_widen_entry NONE
          (range_visit (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks lbl before) lbl ∧
      df_widen_boundary NONE (range_analyze fn) lbl =
        df_widen_boundary NONE
          (range_visit (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks lbl before) lbl ∧
      (∀i. df_widen_at NONE (range_analyze fn) lbl i =
        df_widen_at NONE
          (range_visit (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks lbl before) lbl i) ∧
      (∀p. MEM p (cfg_preds_of (cfg_analyze fn) lbl) ⇒
           df_widen_boundary NONE (range_analyze fn) p = df_widen_boundary NONE before p)
Proof
  rpt strip_tac >> mp_tac (Q.SPEC `fn` range_iteration_final) >>
  strip_tac >> simp[] >>
  `df_widen_visits (range_analyze fn) lbl ≠ 0` by
    metis_tac[range_final_visits] >>
  fs[range_fixpoint_P_def]
QED

Triviality fold_forward_point:
  ∀instrs transfer lbl idx acc im i.
    i ≤ LENGTH instrs ⇒
    FLOOKUP (SND (df_fold_forward transfer lbl instrs idx acc im)) (lbl,idx+i) =
    SOME (FOLDL (λv inst. transfer inst v) acc (TAKE i instrs))
Proof
  Induct >- (simp[df_fold_forward_def, FLOOKUP_UPDATE]) >>
  rpt gen_tac >> Cases_on `i`
  >- (simp[df_fold_forward_def] >>
      Cases_on `df_fold_forward transfer lbl instrs (idx + 1)
        (transfer h acc) (im |+ ((lbl,idx),acc))` >>
      simp[] >> irule (SIMP_RULE std_ss [] df_fold_forward_preserves) >>
      qexistsl_tac [`transfer h acc`, `q`, `idx+1`,
         `im |+ ((lbl,idx),acc)`, `instrs`, `lbl`, `transfer`] >>
      simp[FLOOKUP_UPDATE]) >>
  simp[df_fold_forward_def, arithmeticTheory.ADD_CLAUSES] >>
  rpt strip_tac >>
  `SUC (idx + n) = idx + 1 + n` by decide_tac >>
  metis_tac[]
QED

Triviality range_unknown_fold:
  ∀bbs st bb out.
    out = FOLDL (λs b.
      s with <| dws_inst := FOLDL (λm i. m |+ ((b.bb_label,i),SOME FEMPTY)) s.dws_inst
                                  (COUNT_LIST (LENGTH b.bb_instructions + 1));
                 dws_entry := s.dws_entry |+ (b.bb_label,SOME FEMPTY);
                 dws_boundary := s.dws_boundary |+ (b.bb_label,SOME FEMPTY) |>) st bbs ∧
    (MEM bb bbs ∨
       df_widen_entry NONE st bb.bb_label = SOME FEMPTY ∧
       df_widen_boundary NONE st bb.bb_label = SOME FEMPTY ∧
       (∀i. i ≤ LENGTH bb.bb_instructions ⇒
            df_widen_at NONE st bb.bb_label i = SOME FEMPTY)) ⇒
    df_widen_entry NONE out bb.bb_label = SOME FEMPTY ∧
    df_widen_boundary NONE out bb.bb_label = SOME FEMPTY ∧
    (∀i. i ≤ LENGTH bb.bb_instructions ⇒
         df_widen_at NONE out bb.bb_label i = SOME FEMPTY)
Proof
  Induct >- simp[] >>
  simp[FOLDL, MEM] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >>
  qexists_tac
    `st with <| dws_inst := FOLDL (λm i. m |+ ((h.bb_label,i),SOME FEMPTY)) st.dws_inst
                          (COUNT_LIST (LENGTH h.bb_instructions + 1));
                dws_entry := st.dws_entry |+ (h.bb_label,SOME FEMPTY);
                dws_boundary := st.dws_boundary |+ (h.bb_label,SOME FEMPTY) |>` >>
  simp[df_widen_entry_def, df_widen_boundary_def, df_widen_at_def,
       FLOOKUP_UPDATE, foldl_slots_lookup, MEM_COUNT_LIST] >>
  gvs[df_widen_entry_def, df_widen_boundary_def, df_widen_at_def] >>
  DISJ2_TAC >> Cases_on `h.bb_label = bb.bb_label` >> simp[] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[]
QED

Theorem range_unknown_block:
  ∀fn bb. MEM bb fn.fn_blocks ⇒
    df_widen_entry NONE (range_unknown fn : range_state option df_widen_state) bb.bb_label = SOME FEMPTY ∧
    df_widen_boundary NONE (range_unknown fn : range_state option df_widen_state) bb.bb_label = SOME FEMPTY ∧
    (∀i. i ≤ LENGTH bb.bb_instructions ⇒
       df_widen_at NONE (range_unknown fn : range_state option df_widen_state) bb.bb_label i = SOME FEMPTY)
Proof
  rpt strip_tac >>
  metis_tac[range_unknown_def, range_unknown_fold]
QED

Triviality range_visit_points:
  ∀cfg dfg bbs lbl st bb j e next.
    lookup_block lbl bbs = SOME bb ∧
    j = range_block_entry cfg dfg bbs st lbl (df_widen_visits st lbl + 1) ∧
    e = range_phi_writes dfg bbs st lbl bb.bb_instructions j ∧
    next = range_visit cfg dfg bbs lbl st ⇒
    df_widen_entry NONE next lbl = SOME j ∧
    df_widen_boundary NONE next lbl =
      FOLDL (λv inst. range_transfer_opt (dfg,bbs) inst v)
        (SOME e) bb.bb_instructions ∧
    (∀i. i ≤ LENGTH bb.bb_instructions ⇒
       df_widen_at NONE next lbl i =
         if i < phi_prefix_length bb.bb_instructions then SOME j
         else FOLDL (λv inst. range_transfer_opt (dfg,bbs) inst v)
                (SOME e) (TAKE i bb.bb_instructions))
Proof
  rpt gen_tac >> strip_tac >>
  simp[range_visit_def] >> pairarg_tac >>
  simp[df_widen_entry_def, df_widen_boundary_def, df_widen_at_def,
       FLOOKUP_UPDATE, foldl_slots_lookup, MEM_COUNT_LIST] >>
  conj_tac
  >- metis_tac[df_fold_forward_final, pairTheory.FST] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[] >>
  `FLOOKUP im (lbl,i) = SOME (FOLDL (λv inst. range_transfer_opt (dfg,bbs) inst v)
      (SOME e) (TAKE i bb.bb_instructions))` by
    (mp_tac (Q.SPECL [`bb.bb_instructions`, `range_transfer_opt (dfg,bbs)`,
       `lbl`, `0`, `SOME e`, `st.dws_inst`, `i`]
       (INST_TYPE [alpha |-> ``:instruction``, beta |-> ``:range_state option``,
                   gamma |-> ``:string``] fold_forward_point)) >>
     fs[]) >>
  simp[]
QED

Triviality fold_range_some:
  ∀instrs ctx rs.
    ∃v. FOLDL (λv inst. range_transfer_opt ctx inst v) (SOME rs) instrs = SOME v
Proof
  Induct >> simp[] >> rpt gen_tac >>
  `range_transfer_opt ctx h (SOME rs) =
     SOME (range_evaluate_inst (FST ctx) h rs)` by simp[range_transfer_opt_def] >>
  simp[]
QED

Triviality phi_prefix_fold:
  ∀instrs ctx rs.
    FOLDL (λv inst. range_transfer_opt ctx inst v) (SOME rs)
      (TAKE (phi_prefix_length instrs) instrs) = SOME rs
Proof
  Induct >> simp[phi_prefix_length_def] >> rpt gen_tac >>
  IF_CASES_TAC >> simp[] >>
  `range_transfer_opt ctx h (SOME rs) = SOME rs` by
    simp[range_transfer_opt_def, range_evaluate_inst_def] >>
  simp[]
QED

Triviality range_visit_block_facts:
  ∀cfg dfg bbs lbl st bb j e next.
    lookup_block lbl bbs = SOME bb ∧
    j = range_block_entry cfg dfg bbs st lbl (df_widen_visits st lbl + 1) ∧
    e = range_phi_writes dfg bbs st lbl bb.bb_instructions j ∧
    next = range_visit cfg dfg bbs lbl st ⇒
    df_widen_at NONE next lbl 0 = SOME j ∧
    df_widen_entry NONE next lbl = SOME j ∧
    df_widen_at NONE next lbl (phi_prefix_length bb.bb_instructions) = SOME e ∧
    df_widen_at NONE next lbl (LENGTH bb.bb_instructions) =
      df_widen_boundary NONE next lbl ∧
    (∀i. i ≤ LENGTH bb.bb_instructions ⇒
       ∃rs. df_widen_at NONE next lbl i = SOME rs) ∧
    (∀i. i < LENGTH bb.bb_instructions ∧ (EL i bb.bb_instructions).inst_opcode ≠ PHI ⇒
       df_widen_at NONE next lbl (SUC i) =
       range_transfer_opt (dfg,bbs) (EL i bb.bb_instructions)
         (df_widen_at NONE next lbl i))
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`cfg`, `dfg`, `bbs`, `lbl`, `st`, `bb`,
                  `j`, `e`, `next`] range_visit_points) >>
  impl_tac >- simp[] >> strip_tac >>
  `phi_prefix_length bb.bb_instructions ≤ LENGTH bb.bb_instructions` by
    simp[phi_prefix_length_le] >>
  rpt conj_tac
  >- (qpat_assum `∀i. _ ⇒ df_widen_at NONE next lbl i = _`
      (qspec_then `0` mp_tac) >>
      simp[] >> Cases_on `bb.bb_instructions` >>
      gvs[phi_prefix_length_def, range_phi_writes_def] >> rw[] >> gvs[])
  >- first_assum ACCEPT_TAC
  >- (qpat_assum `∀i. _ ⇒ df_widen_at NONE next lbl i = _`
      (qspec_then `phi_prefix_length bb.bb_instructions` mp_tac) >>
      simp[phi_prefix_fold])
  >- (qpat_assum `∀i. _ ⇒ df_widen_at NONE next lbl i = _`
      (qspec_then `LENGTH bb.bb_instructions` mp_tac) >>
      simp[])
  >- (rpt strip_tac >>
      qpat_assum `∀i. _ ⇒ df_widen_at NONE next lbl i = _`
        (qspec_then `i` mp_tac) >>
      simp[] >> IF_CASES_TAC >> simp[fold_range_some]) >>
  rpt strip_tac >>
  `¬(i < phi_prefix_length bb.bb_instructions)` by
    metis_tac[phi_prefix_length_el_phi] >>
  `SUC i ≤ LENGTH bb.bb_instructions ∧
   ¬(SUC i < phi_prefix_length bb.bb_instructions)` by decide_tac >>
  qpat_assum `∀i. _ ⇒ df_widen_at NONE next lbl i = _`
    (fn th => mp_tac (Q.SPEC `i` th) >> mp_tac (Q.SPEC `SUC i` th)) >>
  simp[] >>
  `TAKE (SUC i) bb.bb_instructions =
   TAKE i bb.bb_instructions ++ [EL i bb.bb_instructions]` by
    simp[GSYM SNOC_APPEND, SNOC_EL_TAKE] >>
  simp[FOLDL_APPEND]
QED

(* The position equations and the predecessor snapshot used for PHI and
   successor soundness. They also hold with the conservative fallback. *)
Theorem range_fixpoint:
  ∀fn lbl bb.
    wf_function fn ∧ MEM lbl (cfg_analyze fn).cfg_dfs_pre ∧
    lookup_block lbl fn.fn_blocks = SOME bb ⇒
    df_widen_at NONE (range_analyze fn) lbl 0 =
      df_widen_entry NONE (range_analyze fn) lbl ∧
    df_widen_at NONE (range_analyze fn) lbl (LENGTH bb.bb_instructions) =
      df_widen_boundary NONE (range_analyze fn) lbl ∧
    (∀i. i ≤ LENGTH bb.bb_instructions ⇒
       ∃rs. df_widen_at NONE (range_analyze fn) lbl i = SOME rs) ∧
    (∀i. i < LENGTH bb.bb_instructions ∧ (EL i bb.bb_instructions).inst_opcode ≠ PHI ⇒
       df_widen_at NONE (range_analyze fn) lbl (SUC i) = SOME FEMPTY ∨
       df_widen_at NONE (range_analyze fn) lbl (SUC i) =
         range_transfer_opt (dfg_build_function fn,fn.fn_blocks) (EL i bb.bb_instructions)
           (df_widen_at NONE (range_analyze fn) lbl i)) ∧
    (range_analyze fn = range_unknown fn ∨
     ∃before j e.
       j = range_block_entry (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks
             before lbl (df_widen_visits before lbl + 1) ∧
       e = range_phi_writes (dfg_build_function fn) fn.fn_blocks before lbl bb.bb_instructions j ∧
       df_widen_at NONE (range_analyze fn) lbl 0 = SOME j ∧
       df_widen_at NONE (range_analyze fn) lbl (phi_prefix_length bb.bb_instructions) = SOME e ∧
       (∀p. MEM p (cfg_preds_of (cfg_analyze fn) lbl) ⇒
            df_widen_boundary NONE (range_analyze fn) p = df_widen_boundary NONE before p))
Proof
  rpt gen_tac >> strip_tac >>
  `bb.bb_label = lbl ∧ MEM bb fn.fn_blocks` by
    metis_tac[lookup_block_label, lookup_block_MEM] >>
  mp_tac (Q.SPECL [`fn`, `lbl`] range_settled_visit) >>
  impl_tac >- simp[] >> simp_tac std_ss [LET_THM] >> strip_tac
  >- (mp_tac (Q.SPECL [`fn`, `bb`] range_unknown_block) >>
      simp[] >> strip_tac >> gvs[]) >>
  qabbrev_tac `j = range_block_entry (cfg_analyze fn) (dfg_build_function fn)
      fn.fn_blocks before lbl (df_widen_visits before lbl + 1)` >>
  qabbrev_tac `e = range_phi_writes (dfg_build_function fn) fn.fn_blocks
      before lbl bb.bb_instructions j` >>
  qabbrev_tac `next = range_visit (cfg_analyze fn) (dfg_build_function fn)
      fn.fn_blocks lbl before` >>
  mp_tac (Q.SPECL [`cfg_analyze fn`, `dfg_build_function fn`,
      `fn.fn_blocks`, `lbl`, `before`, `bb`, `j`, `e`, `next`]
      range_visit_block_facts) >>
  impl_tac >- simp[Abbr `j`, Abbr `e`, Abbr `next`] >>
  strip_tac >>
  rpt conj_tac
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[] >>
  DISJ2_TAC >> qexists_tac `before` >>
  simp[Abbr `j`, Abbr `e`] >> metis_tac[]
QED
