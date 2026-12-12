(* The first restore and its bounded straight-line execution. *)
Theory fmpStageFmpStepsRestoreControl
Ancestors
  venomPassDispatcher
  fmpStageControl fmpStageRel fmpLowerIndexedProps fmpLowerReclaimPlan
  fmpLowerRestoreExec fmpLowerDefs analysisSimDefs venomExecSemantics venomState venomInst
  finite_map list rich_list
  fmpStepContract

(* Only the head is needed: membership does not assert list uniqueness. *)
Theorem fmp_restore_indexed_head:
  fmp_lower_indexed infos ctx runner lbl idx sp restores (inst::insts) =
    SOME (code,leftover,sp') /\
  (!b. MEM ((lbl,idx),b) restores <=> FLOOKUP plan (lbl,idx) = SOME b) /\
  FLOOKUP plan (lbl,idx) = SOME (target:string) ==>
  ?id tail. code = mk_inst id ASSIGN [Var target] [runner] :: tail
Proof
  simp[fmp_lower_indexed_cons] >> rpt strip_tac >>
  drule_all fmp_select_point_plan >> strip_tac >>
  `bases <> [] /\ EVERY (\b. b = target) bases` by metis_tac[] >>
  Cases_on `bases` >> gvs[] >>
  gvs[fmp_emit_restores_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem fmp_restore_target_run:
  lookup_function name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  t.vs_inst_idx < LENGTH bb'.bb_instructions /\
  EL t.vs_inst_idx bb'.bb_instructions =
    mk_inst id ASSIGN [Var target] [runner] /\
  lookup_var target t = SOME value ==>
  (!fuel. fmp_target_run fuel C' name t 1
    ((update_var runner value t) with vs_inst_idx := SUC t.vs_inst_idx)) /\
  (EL t.vs_inst_idx bb'.bb_instructions).inst_opcode = ASSIGN
Proof
  strip_tac >> simp[mk_inst_def] >> gen_tac >>
  simp[fmp_target_run_def, run_insts_def, step_inst_non_invoke,
       mk_inst_def, step_inst_base_opcode_eqs, eval_operand_def,
       arithmeticTheory.ADD1]
QED

Theorem fmp_restore_target_run_zero:
  lookup_function name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  t.vs_inst_idx <= LENGTH bb'.bb_instructions ==>
  !fuel. fmp_target_run fuel C' name t 0 t
Proof
  rpt strip_tac >> simp[fmp_target_run_def, run_insts_def]
QED

(* A reclaim point in a seeded block is at or after the raw seed cut. *)
Theorem fmp_restore_source_cut[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\ fn.fn_fmp_signature = NONE /\
  fn_is_context_entry ctx fn /\ FLOOKUP infos fn.fn_name = SOME info /\
  info.fi_needs_fmp /\ lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
  (bb.bb_label,idx) IN FDOM (fmp_stage_plan infos ctx fn) /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
           bb.bb_label = rl ==> rp <= idx) ==>
  (if fn_entry_label fn = SOME bb.bb_label then
     LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
   else phi_prefix_length bb.bb_instructions) <= idx
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  reverse (Cases_on `fn_entry_label fn = SOME bb.bb_label`)
  >- (simp[] >> drule_all fmp_stage_plan_point >> strip_tac >>
      drule fmpStepReclaimTheory.fmp_reclaim_point_not_prefix >> strip_tac >>
      spose_not_then assume_tac >>
      `idx < phi_prefix_length bb.bb_instructions` by decide_tac >>
      drule venomExecProofsTheory.phi_prefix_length_el_phi >> simp[]) >>
  drule fmpStageControlLayoutTheory.fmp_control_rewrite >>
  disch_then (qspec_then `info` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
  `wf_function efn` by gvs[fmpReclaimDefsTheory.analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by
    fs[fmp_stage_lowered_def] >>
  qpat_x_assum `efn = _` SUBST_ALL_TAC >>
  drule_all fmpRestoreEraseEntryTheory.fmp_checked_split_raw_entry >> strip_tac >>
  drule_all fmp_control_entry_prefix >> strip_tac >>
  `fmp_stage_root infos ctx fn =
     SOME (bb.bb_label,LENGTH users + LENGTH (OPTION_TO_LIST oldpc))` by
    fs[fmp_stage_root_def, fn_entry_label_def, entry_block_def] >>
  simp[]
QED

(* Before the target cut, deleting the seed leaves only parameters or PHIs
   at the same indices. Therefore an ASSIGN head must shift by one. *)
Theorem fmp_restore_seeded_suffix[local]:
  canonical_param_prefix fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  n = (if fn_entry_label fn = SOME lbl then
         LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
       else phi_prefix_length bb.bb_instructions) /\
  DROP m (TAKE n bb.bb_instructions ++ DROP (SUC n) bb.bb_instructions) = i::tail /\
  i.inst_opcode = ASSIGN ==>
  DROP (SUC m) bb.bb_instructions = i::tail
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `n <= LENGTH bb.bb_instructions` by
    (qpat_assum `n = _` SUBST1_TAC >> Cases_on `fn_entry_label fn = SOME lbl` >>
     simp[LENGTH_FILTER_LEQ, venomExecProofsTheory.phi_prefix_length_le]) >>
  `n <= m` by
    (spose_not_then assume_tac >> `m < n` by decide_tac >>
     `(EL m bb.bb_instructions).inst_opcode = ASSIGN` by
       (qpat_x_assum `n = _` kall_tac >>
        `m < LENGTH (TAKE n bb.bb_instructions ++ DROP (SUC n) bb.bb_instructions)` by
          (simp[] >> decide_tac) >>
        qpat_assum `DROP m (_ ++ _) = _` (mp_tac o AP_TERM ``HD : instruction list -> instruction``) >>
        simp[HD_DROP, EL_APPEND1, listTheory.EL_TAKE]) >>
     reverse (Cases_on `fn_entry_label fn = SOME lbl`)
     >- (`m < phi_prefix_length bb.bb_instructions` by fs[] >>
         drule venomExecProofsTheory.phi_prefix_length_el_phi >> simp[]) >>
     Cases_on `fn.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm,
         callLayoutDefsTheory.canonical_param_prefix_def] >>
     drule canonical_entry_params_split >> strip_tac >>
     rename1 `bb.bb_instructions = entry_ps ++ entry_tail` >>
     `FILTER (\j. is_param_opcode j.inst_opcode) entry_ps = entry_ps` by simp[FILTER_EQ_ID] >>
     `FILTER (\j. is_param_opcode j.inst_opcode) entry_tail = []` by
       fs[FILTER_EQ_NIL, callLayoutDefsTheory.no_param_insts_def, EVERY_MEM] >>
     `m < LENGTH entry_ps` by fs[FILTER_APPEND] >>
     `is_param_opcode (EL m entry_ps).inst_opcode` by fs[EVERY_EL] >>
     gvs[EL_APPEND1, is_param_opcode_def]) >>
  qpat_x_assum `n = _` kall_tac >>
  `LENGTH (TAKE n bb.bb_instructions) <= m` by simp[] >>
  `m - n + SUC n = SUC m` by decide_tac >>
  qpat_x_assum `DROP m (_ ++ _) = _` mp_tac >>
  simp[DROP_APPEND2, LENGTH_TAKE, DROP_DROP_T]
QED

Theorem fmp_restore_lowered_code:
  fmp_stage_lowered infos ctx runner fn fn' /\ MEM bb fn.fn_blocks /\
  fn.fn_fmp_signature = NONE /\
  (?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\
  idx < LENGTH bb.bb_instructions /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
           bb.bb_label = rl ==> rp <= idx) /\
  FLOOKUP (fmp_stage_plan infos ctx fn) (bb.bb_label,idx) = SOME target ==>
  ?bb' id root k.
    root =
      (if fn_is_context_entry ctx fn then
         if (?info labels.
               FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp /\
               fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
               MEM bb.bb_label labels)
         then SOME (bb.bb_label,
                if fn_entry_label fn = SOME bb.bb_label then
                  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode)
                                 bb.bb_instructions)
                else phi_prefix_length bb.bb_instructions)
         else NONE
       else fmp_stage_root infos ctx fn) /\
    k = fmp_stage_tidx (fmp_stage_plan infos ctx fn) root
          bb.bb_label bb.bb_instructions idx /\
    lookup_block bb.bb_label fn'.fn_blocks = SOME bb' /\
    k < LENGTH bb'.bb_instructions /\
    EL k bb'.bb_instructions = mk_inst id ASSIGN [Var target] [runner]
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `idx <= LENGTH bb.bb_instructions` by simp[] >>
  drule_all fmp_stage_tidx_code >>
  disch_then (qx_choose_then `bb'` strip_assume_tac) >>
  `ALL_DISTINCT (fn_labels fn)` by
    (drule fmpStageControlLayoutTheory.fmp_control_analyzed_labels >>
     simp[GSYM fn_labels_def]) >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule venomExecProofsTheory.MEM_lookup_block >> simp[GSYM fn_labels_def]) >>
  (* The walk is indexed in the stripped block, not the raw source. *)
  `(EL idx bb.bb_instructions).inst_opcode <> SETFMP /\
   FLOOKUP plan (bb.bb_label,eidx) = SOME target` by
    (`analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
        (strip_dalloca_restores fn) = SOME plan` by
       (qpat_assum `ectx = _` (SUBST1_TAC o SYM) >>
        qpat_assum `efn = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
     drule_all fmpRestoreErasePlanTheory.fmp_stage_plan_lookup >>
     disch_then (qspec_then `idx` mp_tac) >>
     Cases_on `(EL idx bb.bb_instructions).inst_opcode = SETFMP` >> simp[]) >>
  `eidx < LENGTH (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions)` by
    (drule_all fmpRestoreEraseShapeTheory.fmp_erased_index_insts >> simp[]) >>
  `!b. MEM ((bb.bb_label,eidx),b) restores <=> FLOOKUP plan (bb.bb_label,eidx) = SOME b`
    by simp[] >>
  qpat_x_assum `fmp_lower_indexed _ _ _ _ _ _ _ _ = _` mp_tac >>
  qpat_assum `eidx < LENGTH (FILTER _ _)` (fn lt =>
    pure_once_rewrite_tac [MATCH_MP DROP_CONS_EL lt]) >> strip_tac >>
  drule_all fmp_restore_indexed_head >> strip_tac >>
  `!k. DROP k bb'.bb_instructions = mk_inst id ASSIGN [Var target] [runner]::tail ==>
       k < LENGTH bb'.bb_instructions /\
       EL k bb'.bb_instructions = mk_inst id ASSIGN [Var target] [runner]` by
    (gen_tac >> strip_tac >>
     `k < LENGTH bb'.bb_instructions` by
       (qpat_assum `DROP k _ = _` (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
        simp[NoAsms,LENGTH_DROP] >> decide_tac) >>
     simp[] >> qpat_x_assum `DROP k _ = _` (mp_tac o AP_TERM ``HD : instruction list -> instruction``) >>
     simp[HD_DROP]) >>
  qpat_x_assum `efn = _` SUBST_ALL_TAC >>
  qabbrev_tac `seeded = ?info labels. FLOOKUP infos fn.fn_name = SOME info /\
             info.fi_needs_fmp /\
             fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
             MEM bb.bb_label labels` >>
  qexistsl [`bb'`, `id`] >> simp[] >>
  qpat_assum `!k. DROP k _ = _ ==> _` irule >>
  reverse (Cases_on `fn_is_context_entry ctx fn`)
  >- gvs[] >>
  reverse (Cases_on `seeded`)
  >- gvs[] >>
  (* d is the source cut; m is the target index with the seed removed. *)
  qabbrev_tac `d = if fn_entry_label fn = SOME bb.bb_label then
                     LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
                   else phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `m = fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE
                       bb.bb_label bb.bb_instructions idx` >>
  `d <= idx` by
    (`(bb.bb_label,idx) IN FDOM (fmp_stage_plan infos ctx fn)` by fs[FLOOKUP_DEF] >>
     qpat_x_assum `Abbrev (T <=> _)` mp_tac >>
     simp[markerTheory.Abbrev_def] >> strip_tac >>
     drule_all fmp_restore_source_cut >> simp[Abbr `d`]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (SOME (bb.bb_label,d))
       bb.bb_label bb.bb_instructions idx = SUC m` by
    simp[Abbr `m`, fmp_stage_tidx_def, arithmeticTheory.ADD1] >>
  `canonical_param_prefix fn' /\ fn_entry_label fn' = fn_entry_label fn` by
    (qpat_assum `fmp_stage_lowered _ _ _ _ _`
       (strip_assume_tac o SRULE [fmp_stage_lowered_def, LET_THM]) >>
     rename1 `fmp_lower_function_with_info _ _ entry_supply _ = SOME (fn',final_supply)` >>
     `fmp_lower_function (strip_ctx_dalloca_restores ctx) entry_supply
        (strip_dalloca_restores fn) = SOME (fn',final_supply)` by simp[fmp_lower_function_def] >>
     drule fmp_lower_function_canonical_param_prefix >>
     drule fmpStepLayoutTheory.fmp_lower_function_preserves_entry_label >> simp[]) >>
  `bb.bb_label = THE (fn_entry_label fn) <=> fn_entry_label fn = SOME bb.bb_label` by
    (Cases_on `fn.fn_blocks` >- fs[] >>
     simp[fn_entry_label_def, entry_block_def] >>
     iff_tac >> disch_then (ACCEPT_TAC o SYM)) >>
  simp[] >> irule fmp_restore_seeded_suffix >>
  conj_tac >- simp[mk_inst_def] >>
  qexistsl [`fn'`, `bb.bb_label`, `n`] >> gvs[Abbr `m`]
QED

