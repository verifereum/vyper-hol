(* Observable root opcode/output fingerprint for FMP lowering. *)
Theory fmpStageOpBaseRoot
Ancestors
  fmpLowerDefs fmpLowerProps callLayoutDefs fmpStageRel fmpStepLayout fmpStepRewrite o1PassContract
  venomPassDispatcher fmpRestoreEraseProps fmpRestoreEraseShape fmpRestoreEraseEntry
  fmpReclaimDefs fmpEntryRootPhase fmpStageControlLayout fmpAnalysisProps fmpRestoreErase
  list rich_list finite_map venomInst

Theorem fmp_lower_inst_root_free[local]:
  fmp_lower_inst infos ctx runner s inst = SOME (out,s') /\
  inst.inst_opcode <> INITIAL_FMP /\ inst.inst_opcode <> FMP_PARAM ==>
  EVERY (\i. i.inst_opcode <> INITIAL_FMP /\ i.inst_opcode <> FMP_PARAM) out
Proof
  rpt strip_tac >>
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (gvs[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def]) >>
  Cases_on `inst.inst_opcode = DRET`
  >- gvs[fmp_lower_inst_def] >>
  Cases_on `inst.inst_opcode = GETFMP`
  >- gvs[fmp_lower_inst_def, AllCaseEqs()] >>
  Cases_on `inst.inst_opcode = SETFMP`
  >- gvs[fmp_lower_inst_def, AllCaseEqs()] >>
  Cases_on `inst.inst_opcode = RETFMP`
  >- gvs[fmp_lower_inst_def, AllCaseEqs()] >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- gvs[fmp_lower_inst_def, AllCaseEqs()] >>
  gvs[fmp_lower_inst_ordinary, AllCaseEqs()]
QED

Theorem fmp_lower_blocks_root_free[local]:
  fmp_lower_blocks infos ctx runner s restores bbs =
    SOME (FmpBlocksResult out leftover s') /\
  EVERY (\bb. EVERY (\i. i.inst_opcode <> INITIAL_FMP /\
    i.inst_opcode <> FMP_PARAM) bb.bb_instructions) bbs ==>
  EVERY (\bb. EVERY (\i. i.inst_opcode <> INITIAL_FMP /\
    i.inst_opcode <> FMP_PARAM) bb.bb_instructions) out
Proof
  strip_tac >> drule fmp_lower_blocks_every >>
  disch_then (qspec_then `\i. i.inst_opcode <> INITIAL_FMP /\
    i.inst_opcode <> FMP_PARAM` mp_tac) >>
  (impl_tac >- (conj_tac
    >- (rpt strip_tac >> irule fmp_lower_inst_root_free >>
        gvs[EVERY_MEM] >> metis_tac[]) >>
    rpt strip_tac >> irule fmp_emit_restores_every >>
    qexistsl [`bases`, `runner`, `s''`, `s1`] >> simp[mk_inst_def])) >>
  simp[]
QED

Theorem fmp_install_root_filter[local]:
  entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail /\
  (newpc = NONE <=> oldpc = NONE) /\
  EVERY (\bb. EVERY (\i. ~P i) bb.bb_instructions) (entry::rest) /\
  EVERY (\i. ~P i) (OPTION_TO_LIST newpc) /\
  fmp_install_root ctx fn (FmpRootLayout (LENGTH users) root newpc s)
    (entry::rest) = SOME (out,s') ==>
  FILTER P (fn_insts (fn with fn_blocks := out)) =
    FILTER P (OPTION_TO_LIST root)
Proof
  strip_tac >> drule_all fmp_install_root_exact_prefix >> strip_tac >> gvs[] >>
  qpat_x_assum `!s'' root rest fn ctx. _` kall_tac >>
  `FILTER P users = [] /\ FILTER P tail = [] /\
   FILTER P (fn_insts (fn with fn_blocks := rest)) = [] /\
   FILTER P (OPTION_TO_LIST newpc) = []` by
    (gvs[FILTER_EQ_NIL, EVERY_MEM, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  Cases_on `fn_is_context_entry ctx fn` >>
  gvs[fn_insts_def, fn_insts_blocks_def, FILTER_APPEND]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `!i. MEM i (OPTION_TO_LIST oldpc) ==> i.inst_opcode = RETPC_PARAM` by
    (Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def] >>
     metis_tac[split_fmp_entry_retpc_opcode]) >>
  gvs[fmp_make_root_layout_def, AllCaseEqs(), OPTION_TO_LIST_def,
      mk_inst_def, set_param_index_def] >>
  gvs[EVERY_MEM] >> metis_tac[]
QED
*)
Theorem fmp_make_root_layout_filter[local]:
  split_fmp_entry fn = SOME (FmpEntryLayout users oldpc suffix) /\
  fmp_make_root_layout ctx fn info runner s =
    SOME (FmpRootLayout n root newpc s') ==>
  EVERY (\i. i.inst_opcode <> INITIAL_FMP /\ i.inst_opcode <> FMP_PARAM)
    (OPTION_TO_LIST newpc) /\
  MAP (\i. (i.inst_opcode,i.inst_outputs))
    (FILTER (\i. i.inst_opcode = INITIAL_FMP \/ i.inst_opcode = FMP_PARAM)
      (OPTION_TO_LIST root)) =
    if info.fi_needs_fmp /\ ~fn_is_context_entry ctx fn then
    [(FMP_PARAM,[runner])]
  else []
Proof
  strip_tac >>
  `!i. MEM i (OPTION_TO_LIST oldpc) ==> i.inst_opcode = RETPC_PARAM` by
    (Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def] >>
     metis_tac[split_fmp_entry_retpc_opcode]) >>
  Cases_on `info.fi_needs_fmp` >> Cases_on `fn_is_context_entry ctx fn` >>
  Cases_on `oldpc` >>
  gvs[fmp_make_root_layout_def, AllCaseEqs(), OPTION_TO_LIST_def,
      mk_inst_def, set_param_index_def]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  drule_all fmp_make_root_layout_prefix >> strip_tac >> gvs[] >>
  drule_all fmp_make_root_layout_filter >> strip_tac >>
  `EVERY (\bb. EVERY (\i. i.inst_opcode <> INITIAL_FMP /\
    i.inst_opcode <> FMP_PARAM) bb.bb_instructions) fn.fn_blocks` by
    (gvs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, fmpRestoreCheckTheory.pre_fmp_opcode_def, fn_insts_def,
         EVERY_MEM, fn_insts_blocks_MEM] >> metis_tac[]) >>
  drule_all fmp_lower_blocks_root_free >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  `entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def]) >>
  qpat_x_assum `blocks = entry::rest` SUBST_ALL_TAC >>
  drule_at (Pat `fmp_install_root _ _ _ _ = _`)
    (Q.INST [`P` |-> `\i. i.inst_opcode = INITIAL_FMP \/
      i.inst_opcode = FMP_PARAM`] fmp_install_root_filter) >>
  disch_then (qspecl_then [`tail`, `oldpc`] mp_tac) >> gvs[]
QED
*)
(* Proof before the SETFMP redraft - scratch break count, job 1995101 proof
Proof
  strip_tac >>
  drule_all fmp_make_root_layout_prefix >> strip_tac >> gvs[] >>
  drule_all fmp_make_root_layout_filter >> strip_tac >>
  `EVERY (\bb. EVERY (\i. i.inst_opcode <> INITIAL_FMP /\
    i.inst_opcode <> FMP_PARAM) bb.bb_instructions) fn.fn_blocks` by
    (gvs[pre_fmp_ops_def, pre_fmp_opcode_def, fn_insts_def,
         EVERY_MEM, fn_insts_blocks_MEM] >> metis_tac[]) >>
  drule_all fmp_lower_blocks_root_free >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  `entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def]) >>
  qpat_x_assum `blocks = entry::rest` SUBST_ALL_TAC >>
  drule_at (Pat `fmp_install_root _ _ _ _ = _`)
    (Q.INST [`P` |-> `\i. i.inst_opcode = INITIAL_FMP \/
      i.inst_opcode = FMP_PARAM`] fmp_install_root_filter) >>
  disch_then (qspecl_then [`tail`, `oldpc`] mp_tac) >> gvs[]
QED
*)
Triviality pre_fmp_no_root_opcodes:
  pre_fmp_syntax_ok fn ==>
  EVERY (\bb. EVERY (\i. i.inst_opcode <> INITIAL_FMP /\
    i.inst_opcode <> FMP_PARAM) bb.bb_instructions) fn.fn_blocks
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM i (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists_tac `bb` >> simp[]) >>
  dxrule_all pre_fmp_syntax_ok_opcode >>
  simp[fmpRestoreCheckTheory.pre_fmp_opcode_def] >> metis_tac[]
QED

Theorem fmp_install_checked_root_filter[local]:
  split_fmp_entry fn = SOME (FmpEntryLayout users oldpc suffix) /\
  analyze_fmp_reclaims infos ctx fn = SOME plan /\
  fmp_make_root_layout ctx fn info runner s0 =
    SOME (FmpRootLayout n root newpc s1) /\
  fmp_lower_blocks infos ctx runner s1 (fmp_plan_to_alist fn plan) fn.fn_blocks =
    SOME (FmpBlocksResult blocks leftover s2) /\
  fmp_install_root ctx fn (FmpRootLayout n root newpc s2) blocks = SOME (out,s3) /\
  pre_fmp_syntax_ok fn ==>
  MAP (\i. (i.inst_opcode,i.inst_outputs))
    (FILTER (\i. i.inst_opcode = INITIAL_FMP \/ i.inst_opcode = FMP_PARAM)
      (fn_insts (fn with fn_blocks := out))) =
    if info.fi_needs_fmp /\ ~fn_is_context_entry ctx fn then
      [(FMP_PARAM,[runner])]
    else []
Proof
  strip_tac >>
  drule pre_fmp_no_root_opcodes >> strip_tac >>
  drule_all fmp_make_root_layout_prefix >> strip_tac >> gvs[] >>
  drule_all fmp_make_root_layout_filter >> strip_tac >>
  drule_all fmp_lower_blocks_root_free >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  `entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def]) >>
  qpat_x_assum `blocks = entry::rest` SUBST_ALL_TAC >>
  drule_at (Pat `fmp_install_root _ _ _ _ = _`)
    (Q.INST [`P` |-> `\i. i.inst_opcode = INITIAL_FMP \/
      i.inst_opcode = FMP_PARAM`] fmp_install_root_filter) >>
  disch_then (qspecl_then [`tail`, `oldpc`] mp_tac) >> gvs[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  simp[fmp_stage_lowered_def] >> rpt strip_tac >>
  qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _`
    (strip_assume_tac o SRULE [fmp_lower_function_with_info_def, AllCaseEqs()]) >>
  gvs[] >> drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def]
  >- (gvs[fmp_stage_root_def, fn_insts_def, FILTER_EQ_NIL,
          fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, fmpRestoreCheckTheory.pre_fmp_opcode_def, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `root_layout` >> gvs[] >>
  `?users oldpc suffix. split_fmp_entry fn = SOME (FmpEntryLayout users oldpc suffix)` by
    (gvs[fmp_make_root_layout_def, AllCaseEqs()] >> metis_tac[]) >>
  drule_all fmp_install_checked_root_filter >> strip_tac >>
  Cases_on `fn.fn_blocks` >>
  gvs[fmp_stage_root_def, split_fmp_entry_def, fn_insts_def] >>
  Cases_on `info.fi_needs_fmp` >> simp[]
QED
*)
(* Proof before the SETFMP redraft - scratch break count, job 1996411 proof
Proof
  simp[fmp_stage_lowered_def] >> rpt strip_tac >>
  qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _`
    (strip_assume_tac o SRULE [fmp_lower_function_with_info_def, AllCaseEqs()]) >>
  gvs[] >>
  TRY (qpat_x_assum `(case fmp_checked_seal _ _ _ _ of NONE => _ | SOME _ => _) = _`
    (strip_assume_tac o SRULE [AllCaseEqs()])) >>
  gvs[] >> drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def]
  >- (gvs[fmp_stage_root_def, fn_insts_def, FILTER_EQ_NIL,
          pre_fmp_ops_def, pre_fmp_opcode_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `fmp_signature_syntax_wf _ _` kall_tac >>
  qpat_x_assum `fmp_checked_seal _ _ _ _ = _` kall_tac >>
  `?users oldpc suffix. split_fmp_entry fn = SOME (FmpEntryLayout users oldpc suffix)` by
    (gvs[fmp_make_root_layout_def, AllCaseEqs()] >> metis_tac[]) >>
  `(fmp_stage_root infos ctx fn = NONE <=> ~info.fi_needs_fmp)` by
    (drule split_fmp_entry_reconstruct >> strip_tac >> simp[fmp_stage_root_def]) >>
  Cases_on `fmp_stage_root infos ctx fn` >> gvs[fn_insts_def] >>
  TRY (simp[fmp_install_entry_roots_def, FLOOKUP_EMPTY, MAP_ID] >>
       drule_all fmp_install_checked_root_filter >> simp[fn_insts_def] >> NO_TAC) >>
  `blocks' = blocks` by
    (`n = LENGTH users /\ root = NONE /\ retpc = oldpc` by
       gvs[fmp_make_root_layout_def] >>
     gvs[] >> drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
     Cases_on `oldpc` >>
     gvs[fmp_install_root_def, OPTION_TO_LIST_def, TAKE_APPEND1, DROP_APPEND,
         DROP_LENGTH_TOO_LONG, basic_block_component_equality]) >>
  gvs[] >>
  `EVERY (\bb. EVERY (\i. i.inst_opcode <> INITIAL_FMP /\
    i.inst_opcode <> FMP_PARAM) bb.bb_instructions) fn.fn_blocks` by
    (gvs[pre_fmp_ops_def, pre_fmp_opcode_def, fn_insts_def,
         EVERY_MEM, fn_insts_blocks_MEM] >> metis_tac[]) >>
  drule_all fmp_lower_blocks_root_free >> strip_tac >>
  `!lbl. IS_SOME (FLOOKUP roots lbl) <=> MEM lbl labels` by
    metis_tac[fmpEntryRootPhaseTheory.fmp_entry_roots_domain] >>
  `!lbl i. FLOOKUP roots lbl = SOME i ==>
    i.inst_opcode = INITIAL_FMP /\ i.inst_outputs = [runner]` by
    (rpt gen_tac >> strip_tac >> drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >>
     disch_then (qspec_then `0` strip_assume_tac) >> simp[]) >>
  `!bbs. EVERY (\bb. EVERY (\i. i.inst_opcode <> INITIAL_FMP /\
    i.inst_opcode <> FMP_PARAM) bb.bb_instructions) bbs ==>
    MAP (\i. (i.inst_opcode,i.inst_outputs))
      (FILTER (\i. i.inst_opcode = INITIAL_FMP \/ i.inst_opcode = FMP_PARAM)
        (fn_insts_blocks (fmp_install_entry_roots (THE (fn_entry_label fn)) roots bbs))) =
    MAP (\lbl. (INITIAL_FMP,[runner]))
      (FILTER (\lbl. MEM lbl labels) (MAP (\bb. bb.bb_label) bbs))` by
    (simp[fmp_install_entry_roots_def] >>
     Induct >> simp[fn_insts_blocks_def] >> rpt strip_tac >>
     Cases_on `FLOOKUP roots h.bb_label` >>
     qpat_x_assum `!lbl. IS_SOME (FLOOKUP _ _) <=> _`
       (qspec_then `h.bb_label` mp_tac) >>
     simp[] >> strip_tac
     >- (simp[fn_insts_blocks_def, FILTER_APPEND, MAP_APPEND] >>
         simp[FILTER_EQ_NIL]) >>
     `!n. FILTER (\i. i.inst_opcode = INITIAL_FMP \/ i.inst_opcode = FMP_PARAM)
              (TAKE n h.bb_instructions) = [] /\
          FILTER (\i. i.inst_opcode = INITIAL_FMP \/ i.inst_opcode = FMP_PARAM)
              (DROP n h.bb_instructions) = []` by
       simp[FILTER_EQ_NIL, EVERY_TAKE, EVERY_DROP] >>
     qpat_assum `!lbl i. FLOOKUP roots lbl = SOME i ==> _` drule >>
     strip_tac >> simp[fn_insts_blocks_def, FILTER_APPEND, MAP_APPEND]) >>
  qpat_x_assum `!bbs. EVERY _ bbs ==> _` (qspec_then `blocks` drule) >>
  disch_then (pure_once_rewrite_tac o single) >>
  drule fmp_lower_blocks_preserves_labels >>
  disch_then (pure_once_rewrite_tac o single) >>
  simp[rich_listTheory.FILTER_MAP, MAP_MAP_o, combinTheory.o_DEF]
QED
*)
Theorem fmp_install_entry_root_fingerprint[local]:
  (!lbl. IS_SOME (FLOOKUP roots lbl) <=> MEM lbl labels) /\
  (!lbl i. FLOOKUP roots lbl = SOME i ==>
    i.inst_opcode = INITIAL_FMP /\ i.inst_outputs = [runner]) ==>
  !bbs. EVERY (\bb. EVERY (\i. i.inst_opcode <> INITIAL_FMP /\
    i.inst_opcode <> FMP_PARAM) bb.bb_instructions) bbs ==>
    MAP (\i. (i.inst_opcode,i.inst_outputs))
      (FILTER (\i. i.inst_opcode = INITIAL_FMP \/ i.inst_opcode = FMP_PARAM)
        (fn_insts_blocks (fmp_install_entry_roots lbl roots bbs))) =
    MAP (\l. (INITIAL_FMP,[runner]))
      (FILTER (\l. MEM l labels) (MAP (\bb. bb.bb_label) bbs))
Proof
  strip_tac >>
  simp[fmp_install_entry_roots_def] >>
  Induct >> simp[fn_insts_blocks_def] >> rpt strip_tac >>
  Cases_on `FLOOKUP roots h.bb_label` >>
  qpat_x_assum `!l. IS_SOME (FLOOKUP roots l) <=> _`
    (qspec_then `h.bb_label` mp_tac) >>
  simp[] >> strip_tac
  >- simp[fn_insts_blocks_def, FILTER_APPEND, MAP_APPEND, FILTER_EQ_NIL] >>
  `!n. FILTER (\i. i.inst_opcode = INITIAL_FMP \/ i.inst_opcode = FMP_PARAM)
           (TAKE n h.bb_instructions) = [] /\
       FILTER (\i. i.inst_opcode = INITIAL_FMP \/ i.inst_opcode = FMP_PARAM)
           (DROP n h.bb_instructions) = []` by
    simp[FILTER_EQ_NIL, EVERY_TAKE, EVERY_DROP] >>
  qpat_assum `!l i. FLOOKUP roots l = SOME i ==> _` drule >>
  strip_tac >> simp[fn_insts_blocks_def, FILTER_APPEND, MAP_APPEND]
QED

Theorem fmp_stage_lowered_root_fingerprint:
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\
  fmp_stage_lowered infos ctx runner fn fn' ==>
  MAP (\i. (i.inst_opcode,i.inst_outputs))
    (FILTER (\i. i.inst_opcode = INITIAL_FMP \/ i.inst_opcode = FMP_PARAM)
      (fn_insts fn')) =
    case fmp_stage_root infos ctx fn of
      NONE => []
    | SOME p =>
        if fn_is_context_entry ctx fn then
          (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
             NONE => []
           | SOME labels =>
               MAP (\bb. (INITIAL_FMP,[runner]))
                 (FILTER (\bb. MEM bb.bb_label labels) fn.fn_blocks))
        else [(FMP_PARAM,[runner])]
Proof
  strip_tac >>
  `?info. FLOOKUP infos fn.fn_name = SOME info` by
    (fs[fmp_stage_lowered_def] >>
     `MEM (strip_dalloca_restores fn) (strip_ctx_dalloca_restores ctx).ctx_functions` by
       (simp[strip_ctx_dalloca_restores_def, MEM_MAP] >>
        qexists_tac `fn` >> simp[] >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
     drule_all analyze_fmp_context_coverage >> simp[]) >>
  `(strip_dalloca_restores fn).fn_fmp_signature = NONE` by
    simp[strip_dalloca_restores_def] >>
  `pre_fmp_syntax_ok (strip_dalloca_restores fn)` by
    metis_tac[fmp_strip_pre_fmp_syntax] >>
  Cases_on `info.fi_needs_fmp \/ info.fi_publishes_fmp`
  >- (drule_all fmp_control_rewrite >>
      qpat_x_assum `info.fi_needs_fmp \/ info.fi_publishes_fmp` kall_tac >>
      strip_tac >> gvs[fmp_strip_context_entry] >>
      `wf_function (strip_dalloca_restores fn)` by
        gvs[analyze_fmp_reclaims_def, AllCaseEqs()] >>
      `fmp_stage_root infos (strip_ctx_dalloca_restores ctx) (strip_dalloca_restores fn) =
       fmp_stage_root infos ctx fn` by
        (irule fmp_stage_root_strip >> simp[] >> fs[fmp_stage_lowered_def]) >>
      `(fmp_stage_root infos ctx fn = NONE <=> ~info.fi_needs_fmp)` by
        (qpat_x_assum `fmp_stage_root infos (strip_ctx_dalloca_restores _) _ = _`
           (fn th => once_rewrite_tac[GSYM th]) >>
         qpat_assum `split_fmp_entry (strip_dalloca_restores _) = _`
           (strip_assume_tac o MATCH_MP split_fmp_entry_reconstruct) >>
         simp[fmp_stage_root_def]) >>
      Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp`
      >- (gvs[] >>
          drule pre_fmp_no_root_opcodes >> strip_tac >>
          `root = NONE /\ newpc = oldpc` by gvs[fmp_make_root_layout_def, fmp_strip_context_entry] >>
          gvs[] >> drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
          `out = blocks` by
            (qpat_x_assum `blocks = entry::rest` SUBST_ALL_TAC >>
             Cases_on `newpc` >>
             gvs[fmp_install_root_def, OPTION_TO_LIST_def, TAKE_APPEND1, DROP_APPEND,
                 DROP_LENGTH_TOO_LONG, basic_block_component_equality]) >>
          Cases_on `fmp_stage_root infos ctx fn` >> gvs[fn_insts_def] >>
          gvs[] >> drule_all fmp_lower_blocks_root_free >> strip_tac >>
          `!lbl. IS_SOME (FLOOKUP roots lbl) <=> MEM lbl labels` by
            metis_tac[fmpEntryRootPhaseTheory.fmp_entry_roots_domain] >>
          `!lbl i. FLOOKUP roots lbl = SOME i ==>
            i.inst_opcode = INITIAL_FMP /\ i.inst_outputs = [runner]` by
            (rpt gen_tac >> strip_tac >> drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >>
             disch_then (qspec_then `0` strip_assume_tac) >> simp[]) >>
          drule_all fmp_install_entry_root_fingerprint >>
          disch_then (pure_once_rewrite_tac o single) >>
          drule fmp_lower_blocks_preserves_labels >>
          disch_then (pure_once_rewrite_tac o single) >>
          simp[rich_listTheory.FILTER_MAP, MAP_MAP_o, combinTheory.o_DEF,
               fmpRestoreEraseTheory.strip_dalloca_restores_def]) >>
      gvs[] >>
      mp_tac (Q.INST [`fn` |-> `strip_dalloca_restores fn`,
        `ctx` |-> `strip_ctx_dalloca_restores ctx`, `n` |-> `LENGTH users`,
        `s1` |-> `layout_s`, `s3` |-> `s2`, `leftover` |-> `[]`]
        fmp_install_checked_root_filter) >>
      Cases_on `fmp_stage_root infos ctx fn` >>
      gvs[fn_insts_def, fmp_install_entry_roots_def, FLOOKUP_EMPTY, MAP_ID,
          fmp_strip_context_entry]) >>
  `fn'.fn_blocks = (strip_dalloca_restores fn).fn_blocks` by
    (fs[fmp_stage_lowered_def, fmp_lower_function_with_info_def, AllCaseEqs(),
        fmpRestoreEraseTheory.strip_dalloca_restores_def] >>
     drule fmp_checked_seal_some >> simp[fmp_seal_def]) >>
  mp_tac (Q.INST [`fn` |-> `strip_dalloca_restores fn`] pre_fmp_no_root_opcodes) >>
  simp[] >> strip_tac >>
  gvs[fmp_stage_root_def, fn_insts_def, FILTER_EQ_NIL, EVERY_MEM, fn_insts_blocks_MEM] >>
  metis_tac[]
QED
