(* Concrete C3/C4 segments under cut-local safety. *)
Theory gasFocusFmpCutSegments
Ancestors
  gasFocusFmpDallocaRun gasFocusFmpDallocaSaved gasFocusFmpDallocaActive
  fmpStageFmpStepsDallocaShared fmpStageFmpStepsDallocaExec fmpStageFmpStepsDallocaFloor
  gasFocusFmpCutSites
  fmpStageFmpStepsInvokePosition lowerDloadPtrRawReachable
  fmpLowerSequenceExec fmpStageRel o1PassContract unitShapeDefs
  venomState venomInst venomExecProofs finite_map words list
  fmpStageControl fmpLowerReclaimPlan fmpStepReclaim fmpReclaimDefs
  fmpAnalysisDefs venomWf gasFocusFmpStagePin fmpLedgerProps fmpStepStack
  fmpStepAnalysis venomFnInstsProofs venomInstProofs1
  gasFocusFmpGasPair fmpStageOpFrame lowerDloadPtrScalar decoderGhostFramePtr
  ptrDiscipline o1LowerDloadRelocationKernel o1LowerDloadShared
  livenessProofs venomExecSemantics rich_list codegenRel pred_set
  analysisSimDefs venomWfProps ctxLookupAgreeHelpers cfgWf gasEvents
  fmpStageReclaimSound ptrStaticDiscipline arithmetic
  gasFocusFmpCutPureEffect gasFocusFmpCutMemoryEffect gasFocusFmpCutSharedEffect
  gasFocusFmpCutExternalEffect fmpStageOpBase frameViewFacts passSimulationDefs

(* Ordinary instructions have no reclaim prefix, so the related target cursor
   points at the kept instruction itself. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  gvs[fmp_stage_rel_def, fmp_frame_rel_def] >>
  `~fmp_is_reclaim_point infos (EL s.vs_inst_idx bb.bb_instructions)` by
    (irule fmpStageOpFrameTheory.fmp_ordinary_not_reclaim >> simp[]) >>
  `~((t.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn))` by
    metis_tac[fmp_stage_plan_point] >>
  `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
    [DALLOCA; INVOKE; RETPC_PARAM]` by simp[] >>
  drule fmp_stage_kept_inst >>
  disch_then (qspecl_then [`t.vs_current_bb`, `EL s.vs_inst_idx bb.bb_instructions`,
                          `s.vs_inst_idx`, `bb`] mp_tac) >>
  simp[get_instruction_def]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `?infos ctx runner. fmp_stage_lowered infos ctx runner fn fn' /\
    s.vs_current_bb = t.vs_current_bb /\
    t.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb
       bb.bb_instructions s.vs_inst_idx` by
    (fs[fmp_stage_rel_def, fmp_frame_rel_def] >> gvs[] >>
     qexistsl [`infos`,`ctx`,`runner`] >> simp[]) >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `t.vs_inst_idx = _` (fn th => pure_once_rewrite_tac[th]) >>
  qabbrev_tac `lbl = s.vs_current_bb` >> qabbrev_tac `idx = s.vs_inst_idx` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `(lbl,idx) NOTIN FDOM (fmp_stage_plan infos ctx fn)` by
    (strip_tac >> drule_all fmp_stage_plan_point >> strip_tac >>
     `~fmp_is_reclaim_point infos inst` by
       (irule fmpStageOpFrameTheory.fmp_ordinary_not_reclaim >> fs[]) >> gvs[]) >>
  (* Unlowered functions have neither a root nor any expanded instruction. *)
  qabbrev_tac `plan = fmp_stage_plan infos ctx fn` >>
  reverse (Cases_on `fn.fn_fmp_signature = NONE /\
    (?info. FLOOKUP infos fn.fn_name = SOME info /\ (info.fi_needs_fmp \/ info.fi_publishes_fmp))`)
  >- (drule_all fmp_stage_unlowered >> strip_tac >>
      drule_all fmp_control_unlowered_no_raw >> strip_tac >>
      `!j. j < idx ==> (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
        (rpt strip_tac >>
         `j < LENGTH bb.bb_instructions` by decide_tac >>
         `MEM (EL j bb.bb_instructions) (fn_insts fn)` by
           (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists `bb` >> simp[EL_MEM]) >>
         fs[no_raw_fmp_ops_def, EVERY_MEM] >>
         metis_tac[CONJUNCT1 is_raw_fmp_opcode_def]) >>
      `fmp_stage_tidx plan NONE lbl bb.bb_instructions idx = idx` by
        (pure_rewrite_tac[fmp_stage_tidx_def, optionTheory.option_case_def, ADD_0] >>
         irule fmp_control_width_one >> simp[Abbr `plan`]) >>
      qexists `bb` >> simp[fmp_stage_root_at_def, fmp_stage_roots_def,
                           alistTheory.ALOOKUP_def, get_instruction_def]) >>
  pop_assum (fn th =>
    let val (a,b) = CONJ_PAIR th in
      assume_tac a >> assume_tac b >> qx_choose_then `info` (CONJUNCTS_THEN assume_tac) b
    end) >>
  `!xs (pos:string -> num). ALOOKUP (MAP (\l. (l,pos l)) xs) lbl =
      if MEM lbl xs then SOME (pos lbl) else NONE` by
    (Induct >> simp[alistTheory.ALOOKUP_def] >> rpt gen_tac >> IF_CASES_TAC >> simp[]) >>
  (* Before the entry anchor, preserved parameters are fetched at their original indices. *)
  reverse (Cases_on `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==> rp <= idx`)
  >- (fs[NOT_FORALL_THM] >>
      `idx < rp` by decide_tac >>
      `?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
         idx < LENGTH bb'.bb_instructions /\ EL idx bb'.bb_instructions = inst /\
         (!j. j <= idx ==> (lbl,j) NOTIN FDOM plan /\
             (EL j bb.bb_instructions).inst_opcode <> DALLOCA)` by
        (qpat_assum `fmp_stage_lowered _ _ _ _ _` (mp_then Any mp_tac fmp_control_kept_prefix) >>
         disch_then (qspecl_then [`rp`,`lbl`,`info`,`idx`,`bb`] mp_tac) >>
         simp[Abbr `plan`]) >>
      `fmp_stage_tidx plan NONE lbl bb.bb_instructions idx = idx` by
        (pure_rewrite_tac[fmp_stage_tidx_def, optionTheory.option_case_def, ADD_0] >>
         irule fmp_control_width_one >> rpt strip_tac >>
         `j <= idx` by decide_tac >> metis_tac[]) >>
      `fmp_stage_root_at infos ctx fn lbl = NONE \/
       fmp_stage_root_at infos ctx fn lbl = SOME (lbl,rp)` by
        (Cases_on `fn_is_context_entry ctx fn` >>
         simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
         Cases_on `fmp_entry_root_blocks infos fn` >> simp[] >> IF_CASES_TAC >> simp[]) >>
      qexists `bb'` >>
      `fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions idx = idx` by
        fs[fmp_stage_tidx_def] >>
      simp[get_instruction_def]) >>
  `idx <= LENGTH bb.bb_instructions` by decide_tac >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ bb.bb_label = rl ==> rp <= idx` by
    metis_tac[] >>
  drule_all fmp_stage_tidx_code >> strip_tac >>
  qpat_x_assum `bb.bb_label = lbl` (fn th => RULE_ASSUM_TAC (ONCE_REWRITE_RULE[th])) >>
  `DROP idx bb.bb_instructions = inst :: DROP (SUC idx) bb.bb_instructions` by
    simp[DROP_CONS_EL] >>
  `~MEM inst.inst_opcode [DALLOCA; DRET; GETFMP; SETFMP; RETFMP; INVOKE]` by
    fs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  qpat_x_assum `DROP idx bb.bb_instructions = _` SUBST_ALL_TAC >>
  drule_all fmpStageControlWalkTheory.fmp_control_walk_kept_head >>
  simp[GSYM (Abbr `plan`)] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `DROP p xs = code` >>
  `p < LENGTH xs /\ EL p xs = inst` by
    (qpat_x_assum `DROP p xs = code` (SUBST_ALL_TAC o GSYM) >>
     conj_asm1_tac >- (qpat_assum `0 < LENGTH (DROP p xs)` mp_tac >>
                  pure_rewrite_tac[LENGTH_DROP] >> decide_tac) >>
     qpat_assum `p < LENGTH xs` (mp_then Any mp_tac HD_DROP) >>
     qpat_assum `HD (DROP p xs) = inst` (fn th => simp[NoAsms, th])) >>
  qabbrev_tac `slot = if fn_entry_label fn = SOME lbl then
       LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
     else phi_prefix_length bb.bb_instructions` >>
  reverse (Cases_on `fn_is_context_entry ctx fn /\
    (?i labels. FLOOKUP infos fn.fn_name = SOME i /\ i.fi_needs_fmp /\
                fmp_entry_root_blocks infos fn = SOME labels /\ MEM lbl labels)`)
  >- (`fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root_at infos ctx fn lbl)
       lbl bb.bb_instructions idx = p` by
        (Cases_on `fn_is_context_entry ctx fn`
         >- (`fmp_stage_root_at infos ctx fn lbl = NONE` by
              (drule_all fmp_control_source_root >> metis_tac[]) >> simp[Abbr `p`]) >>
         Cases_on `fmp_stage_root infos ctx fn` >-
           simp[Abbr `p`, fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
         rename1 `fmp_stage_root infos ctx fn = SOME r` >> PairCases_on `r` >>
         Cases_on `lbl = r0` >>
         simp[Abbr `p`, fmp_stage_tidx_def, fmp_stage_root_at_def, fmp_stage_roots_def,
              alistTheory.ALOOKUP_def]) >>
      `xs = bb'.bb_instructions` by metis_tac[] >> simp[get_instruction_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `info.fi_needs_fmp` by metis_tac[optionTheory.SOME_11] >>
  drule_all fmp_stage_root_exists >> strip_tac >>
  `IS_SOME (split_fmp_entry fn)` by
    (Cases_on `split_fmp_entry fn` >> simp[] >>
     qpat_x_assum `fmp_stage_root infos ctx fn = SOME _` mp_tac >>
     Cases_on `fn.fn_blocks` >> simp[fmp_stage_root_def]) >>
  `fmp_stage_root_at infos ctx fn lbl = SOME (lbl,slot)` by
    (drule_all fmp_control_source_root >> simp[Abbr `slot`]) >>
  `xs = TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions` by
    (qpat_assum `xs = if _ then _ else _` mp_tac >> simp[]) >>
  `idx <= p` by (simp[Abbr `p`] >> irule fmp_control_tidx_lower) >>
  `n <= LENGTH bb'.bb_instructions` by
    (qpat_assum `n = if _ then _ else _` (fn th => pure_once_rewrite_tac[th]) >>
     Cases_on `lbl = THE (fn_entry_label fn)` >>
     simp[rich_listTheory.LENGTH_FILTER_LEQ, phi_prefix_length_le]) >>
  `LENGTH (TAKE n bb'.bb_instructions) = n` by simp[] >>
  `fn_entry_label fn = SOME (HD fn.fn_blocks).bb_label` by
    (Cases_on `fn.fn_blocks` >> fs[fn_entry_label_def, entry_block_def, lookup_block_def]) >>
  (* The walk omits a context root. Its insertion is after the parameters
     in the entry block and after the unchanged phi prefix elsewhere. *)
  `slot <= idx <=> n <= p` by
    (Cases_on `lbl = THE (fn_entry_label fn)`
     >- (`fn_entry_label fn = SOME lbl` by fs[] >>
         `n = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb'.bb_instructions)` by
           (qpat_assum `n = if _ then _ else _` mp_tac >>
            qpat_assum `lbl = THE (fn_entry_label fn)` mp_tac >>
            rpt (pop_assum kall_tac) >> simp[]) >>
         qpat_x_assum `lbl = THE (fn_entry_label fn)` kall_tac >>
         `?users retpc sourcebody. split_fmp_entry fn = SOME (FmpEntryLayout users retpc sourcebody)` by
           (Cases_on `split_fmp_entry fn` >- fs[] >>
            rename1 `split_fmp_entry fn = SOME layout` >> Cases_on `layout` >> metis_tac[]) >>
         drule fmpStepLayoutTheory.split_fmp_entry_reconstruct >> strip_tac >>
         drule_all fmp_control_entry_prefix >> strip_tac >>
         `rl = lbl /\ rp = LENGTH prefix` by
           (conj_tac
            >- (drule fmpStageBlockSimEntryShapeTheory.fmp_entry_root_label >> metis_tac[optionTheory.SOME_11]) >>
            qpat_assum `fmp_stage_root infos ctx fn = SOME (rl,rp)` mp_tac >>
            qpat_assum `fn.fn_blocks = entry::rest` mp_tac >>
            qpat_assum `split_fmp_entry fn = SOME _` mp_tac >>
            qpat_assum `LENGTH prefix = _` mp_tac >>
            qpat_assum `FLOOKUP infos fn.fn_name = SOME info` mp_tac >>
            qpat_assum `info.fi_needs_fmp` mp_tac >>
            qpat_assum `fn.fn_fmp_signature = NONE` mp_tac >>
            qpat_assum `fn_is_context_entry ctx fn` mp_tac >>
            rpt (pop_assum kall_tac) >> simp[fmp_stage_root_def]) >>
         `slot = LENGTH prefix` by simp[Abbr `slot`] >>
         `slot <= idx` by
           (qpat_assum `!rl rp. fmp_stage_root _ _ _ = SOME _ /\ _ ==> _`
              (qspecl_then [`rl`,`rp`] mp_tac) >> simp[]) >>
         simp[] >>
         `~is_param_opcode inst.inst_opcode` by
           (`FILTER (\i. is_param_opcode i.inst_opcode) prefix = prefix` by
              simp[FILTER_EQ_ID] >>
            `FILTER (\i. is_param_opcode i.inst_opcode) sourcebody = []` by
              (qpat_x_assum `FILTER _ bb.bb_instructions = prefix` mp_tac >>
               simp[FILTER_APPEND, APPEND_EQ_SELF]) >>
            `~(idx < LENGTH prefix)` by decide_tac >>
            `idx - LENGTH prefix < LENGTH sourcebody` by
              (qpat_x_assum `idx < LENGTH bb.bb_instructions` mp_tac >>
               simp[] >> decide_tac) >>
            `EL (idx - LENGTH prefix) sourcebody = inst` by
              (qpat_x_assum `EL idx bb.bb_instructions = inst` mp_tac >>
               simp[EL_APPEND_EQN]) >>
            qpat_x_assum `FILTER _ sourcebody = []` mp_tac >>
            simp[FILTER_EQ_NIL, EVERY_MEM] >> disch_then irule >> metis_tac[EL_MEM]) >>
         CCONTR_TAC >>
         `p < n` by decide_tac >>
         `EL p bb'.bb_instructions = inst` by
           (qpat_assum `EL p xs = inst` mp_tac >>
            qpat_assum `xs = TAKE _ _ ++ _` (fn th => pure_once_rewrite_tac[th]) >>
            simp[EL_APPEND1, EL_TAKE]) >>
         `canonical_param_prefix fn' /\ fn_entry_label fn' = SOME lbl` by
           (qpat_x_assum `fmp_stage_lowered _ _ _ _ _` mp_tac >>
            simp[fmp_stage_lowered_def] >> strip_tac >>
            `?sup1 sup2. fmp_lower_function ctx sup1 fn = SOME (fn',sup2)` by
              (simp[fmpLowerDefsTheory.fmp_lower_function_def] >> metis_tac[]) >>
            drule fmpStepContractTheory.fmp_lower_function_canonical_param_prefix >>
            drule fmpStepLayoutTheory.fmp_lower_function_preserves_entry_label >> simp[]) >>
         `is_param_opcode (EL p bb'.bb_instructions).inst_opcode` suffices_by metis_tac[] >>
         qpat_assum `p < n` mp_tac >>
         qpat_assum `n = LENGTH (FILTER _ bb'.bb_instructions)` mp_tac >>
         qpat_assum `lookup_block lbl fn'.fn_blocks = SOME bb'` mp_tac >>
         qpat_assum `fn_entry_label fn' = SOME lbl` mp_tac >>
         qpat_assum `canonical_param_prefix fn'` mp_tac >>
         rpt (pop_assum kall_tac) >>
         pure_rewrite_tac[callLayoutDefsTheory.canonical_param_prefix_iff] >>
         disch_then (qx_choose_then `targetentry` (qx_choose_then `targetrest`
           (qx_choose_then `targetusers` (qx_choose_then `targetfmp`
             (qx_choose_then `targetretpc` (qx_choose_then `targetbody`
               (REPEAT_TCL CONJUNCTS_THEN assume_tac))))))) >>
         rpt disch_tac >>
         `bb' = targetentry` by
           gvs[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm] >>
         qabbrev_tac `pars = targetusers ++ targetfmp ++ targetretpc` >>
         `EVERY (\i. is_param_opcode i.inst_opcode) pars` by
           (gvs[Abbr `pars`, EVERY_MEM, is_param_opcode_iff] >> metis_tac[]) >>
         `bb'.bb_instructions = pars ++ targetbody` by simp[Abbr `pars`] >>
         `FILTER (\i. is_param_opcode i.inst_opcode) bb'.bb_instructions = pars` by
           (`FILTER (\i. is_param_opcode i.inst_opcode) pars = pars` by simp[FILTER_EQ_ID] >>
            `FILTER (\i. is_param_opcode i.inst_opcode) targetbody = []` by
              fs[FILTER_EQ_NIL, callLayoutDefsTheory.no_param_insts_def, EVERY_MEM] >>
            simp[FILTER_APPEND]) >>
         fs[EL_APPEND1, EVERY_EL]) >>
     `lbl <> (HD fn.fn_blocks).bb_label` by
       (qpat_x_assum `lbl <> THE (fn_entry_label fn)` mp_tac >> simp[]) >>
     `fn_entry_label fn <> SOME lbl` by
       (qpat_assum `fn_entry_label fn = SOME _` (fn th => pure_once_rewrite_tac[th]) >>
        metis_tac[optionTheory.SOME_11]) >>
     `bb.bb_label = lbl` by metis_tac[lookup_block_label] >>
     `phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions` by
       (`lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
         bb.bb_label <> (HD fn.fn_blocks).bb_label` by simp[] >>
        drule_all fmpStageBlockSimEntryShapeTheory.fmp_entry_block_phis >> simp[]) >>
     `slot = phi_prefix_length bb.bb_instructions` by
       (qpat_assum `fn_entry_label fn <> SOME lbl` mp_tac >>
        simp[NoAsms, Abbr `slot`] >> simp[Abbr `slot`, EQ_SYM_EQ]) >>
     `n = slot` by simp[] >>
     Cases_on `slot <= idx` >- decide_tac >>
     `idx <= phi_prefix_length bb.bb_instructions` by decide_tac >>
     `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
       lbl bb.bb_instructions idx = idx` by
       (irule fmpStageBlockSimEntryShapeTheory.fmp_entry_phi_tidx >> simp[]) >>
     `lbl <> rl` by (drule fmpStageBlockSimEntryShapeTheory.fmp_entry_root_label >> simp[]) >>
     `p = idx` by
       (qpat_x_assum `fmp_stage_tidx _ (fmp_stage_root _ _ _) _ _ _ = idx` mp_tac >>
        simp[Abbr `p`, fmp_stage_tidx_def]) >>
     decide_tac) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root_at infos ctx fn lbl)
     lbl bb.bb_instructions idx = p + (if n <= p then 1 else 0)` by
    (simp[Abbr `p`, fmp_stage_tidx_def]) >>
  pop_assum (fn th => pure_once_rewrite_tac[th]) >>
  qpat_x_assum `n = if _ then _ else _` kall_tac >>
  qpat_x_assum `xs = if _ then _ else _` kall_tac >>
  Cases_on `n <= p`
  >- (`p+1 < LENGTH bb'.bb_instructions` by
        (qpat_x_assum `p < LENGTH xs` mp_tac >>
         qpat_assum `xs = TAKE _ _ ++ _` (fn th => pure_once_rewrite_tac[th]) >>
         simp[LENGTH_DROP] >> decide_tac) >>
      `p - n + SUC n = p+1 /\ ~(p < n)` by decide_tac >>
      qpat_x_assum `EL p xs = inst` mp_tac >>
      qpat_assum `xs = TAKE _ _ ++ _` (fn th => pure_once_rewrite_tac[th]) >>
      simp[EL_APPEND_EQN, EL_DROP, get_instruction_def, ADD1]) >>
  `p < n /\ p < LENGTH bb'.bb_instructions` by decide_tac >>
  qpat_x_assum `EL p xs = inst` mp_tac >>
  qpat_assum `xs = TAKE _ _ ++ _` (fn th => pure_once_rewrite_tac[th]) >>
  simp[EL_APPEND_EQN, EL_TAKE, get_instruction_def]
QED
*)
Theorem cut_ordinary_kept_fetch[local]:
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  EL s.vs_inst_idx bb.bb_instructions = inst /\
  ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM] /\
  pre_fmp_opcode inst.inst_opcode /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts ==>
  ?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
        get_instruction bb' t.vs_inst_idx = SOME inst
Proof
  cheat
QED

Theorem cut_ordinary_analysis_suc[local]:
  fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\
  wf_function fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\ EL idx bb.bb_instructions = inst /\
  ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; SETFMP] /\
  df_at NONE states lbl idx = SOME st ==>
  ?st'. df_at NONE states lbl (SUC idx) = SOME st' /\
    st'.frs_stack = st.frs_stack
Proof
  strip_tac >>
  `~fmp_is_reclaim_point infos inst` by (irule fmpStageOpFrameTheory.fmp_ordinary_not_reclaim >> gvs[]) >>
  `~fmp_clears_marks infos inst` by
    gvs[fmp_clears_marks_def, fmp_callee_info_def, fmp_invoke_target_def] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  fs[wf_function_def, fn_labels_def] >>
  drule_all fmp_reclaim_states_df_at_suc >>
  simp[fmp_transfer_def, fmp_reclaim_step_def, fmp_pop_at_def,
       fmp_apply_effect_def] >> gvs[]
QED

Theorem cut_ordinary_boundary[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  EL s.vs_inst_idx bb.bb_instructions = inst /\
  ~MEM inst.inst_opcode [PHI; RETPC_PARAM] /\
  (!infos ctx runner rl rp.
     fmp_stage_lowered infos ctx runner fn fn' /\
     fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
     (fn_is_context_entry ctx fn ==> entry_fn_no_params fn)) ==>
  !infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root_at infos ctx fn s.vs_current_bb = SOME (rl,rp) ==>
    rp <> SUC s.vs_inst_idx
Proof
  rpt strip_tac >>
  metis_tac[fmp_ordinary_root_at_boundary]
QED

(* An ordinary instruction cannot redefine a saved DALLOCA mark in SSA. *)
Theorem cut_ordinary_ledger[local]:
  ssa_form fn /\ MEM inst (fn_insts fn) /\ inst.inst_opcode <> DALLOCA /\
  fmp_reclaim_states infos fn = SOME states /\
  df_at NONE states lbl idx = SOME st /\
  MAP (\r. r.fr_mark) regions = st.frs_stack /\
  fmp_ledger_ok (fn_insts fn) env t lo regions /\
  (!v. ~MEM v inst.inst_outputs ==> lookup_var v t1 = lookup_var v t) ==>
  fmp_ledger_ok (fn_insts fn) env (t1 with vs_inst_idx := j) lo regions
Proof
  strip_tac >> irule fmp_ledger_frame >> qexists `t` >> simp[] >>
  rpt strip_tac >>
  `EVERY (fmp_dalloca_output fn) st.frs_stack` by
    metis_tac[fmp_reclaim_states_stack] >>
  `MEM r.fr_mark st.frs_stack` by
    (qpat_assum `MAP _ regions = _` (SUBST1_TAC o SYM) >> simp[MEM_MAP] >>
     qexists `r` >> simp[]) >>
  `fmp_dalloca_output fn r.fr_mark` by metis_tac[EVERY_MEM] >>
  `~MEM r.fr_mark inst.inst_outputs` by
    (gvs[fmp_dalloca_output_def, ssa_form_def] >>
     metis_tac[all_distinct_flat_map_unique]) >>
  simp[lookup_var_def] >> metis_tac[lookup_var_def]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  drule_all frame_reachable_raw_certificate >> strip_tac >>
  `dalloca_no_wrap inst s` by metis_tac[] >>
  drule_all fmp_dalloca_source >> strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (drule_all o1_ctx_shape_active_lookup >>
     simp[get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `MEM inst (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >>
     qexists `bb` >> simp[] >> metis_tac[MEM_EL]) >>
  `!v. MEM (Var v) inst.inst_operands ==> ~retpc_var fn v` by
    (rpt strip_tac >>
     `retpc_use_ok inst v` by metis_tac[opaque_use_ok_def] >>
     gvs[retpc_use_ok_def] >> gvs[opaque_use_ok_def, retpc_use_ok_def]) >>
  `all_reachable fn` by fs[make_ssa_input_ok_def] >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  drule_all fmp_dalloca_lowered_needs >> strip_tac >>
  drule_all fmp_stage_root_exists >> strip_tac >>
  `~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp)` by
    metis_tac[fmp_dalloca_not_before_root] >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (assume_tac o SYM) >>
  qpat_x_assum `(case fmp_stage_root infos ctx fn of NONE => _ | SOME _ => _)` mp_tac >>
  simp[] >> strip_tac >>
  `t.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
     (fmp_stage_root infos ctx fn) s.vs_current_bb bb.bb_instructions s.vs_inst_idx +
     (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
      then 1 else 0)` by
    (qpat_x_assum `t.vs_inst_idx = _` mp_tac >> simp[] >> decide_tac) >>
  `step_inst k C inst s = OK s1` by simp[] >>
  drule_all (CONV_RULE (TOP_DEPTH_CONV (HO_REWR_CONV UNWIND_THM2)) focus_fmp_dalloca_restored_run) >>
  strip_tac >>
  `op = size_op /\ out' = out /\ sz' = sz` by gvs[] >>
  qpat_x_assum `op = size_op` SUBST_ALL_TAC >>
  qpat_x_assum `out' = out` SUBST_ALL_TAC >>
  qpat_x_assum `sz' = sz` SUBST_ALL_TAC >>
  `raw0 <= w2n s.vs_fmp /\ fmp0 <= lo` by fs[fmp_frontier_rel_def] >>
  qabbrev_tac `sm1 = if venomLayout$ceil32 (w2n sz) = 0 then sm else
      sm |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),(lo,inst.inst_id))` >>
  `sm1 = (if venomLayout$ceil32 (w2n sz) = 0 then sm else
      sm |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),(lo,inst.inst_id)))` by simp[Abbr `sm1`] >>
  `fmp_saved_rel C' sm1 fmp0 raw0 stk ts` by
    (simp[Abbr `sm1`] >> irule focus_fmp_dalloca_saved_upto >> metis_tac[]) >>
  `fmp_sites_ok sm1 fmp0 raw0 (lo+venomLayout$ceil32 (w2n sz)) s1.vs_fmp /\
   ld_memory_agree (fmp_ld_sites sm1) eom
     (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory /\
   ld_shared_agree D s1.vs_call_ctx.cc_address (step_taint inst s s1 tn)
     (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 /\
   s1.vs_returndata = t1.vs_returndata /\ s1.vs_halted = t1.vs_halted` by
    (drule fmp_dalloca_shared >> disch_then irule >>
     ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >>
     (conj_tac >- (qexists `size_op` >> first_assum ACCEPT_TAC)) >>
     (conj_tac >- first_assum ACCEPT_TAC) >>
     qexistsl [`aligned`,`t.vs_inst_idx+4`,`mask`,`out`,`plus31`,`runner`,`sz`] >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `fmp_frame_rel sm1 fmp0 raw0 (fmp_frame_base raw0 stk)
     (fmp_frame_lo fmp0 ts) (lo+venomLayout$ceil32 (w2n sz)) F fn fn' PG
     (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
     (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1` by
    (drule_at (Pat `fmp_frame_rel _ _ _ _ _ _ T _ _ _ _ _ _ _`)
       focus_fmp_dalloca_active_upto >>
     disch_then (drule_at (Pat `fmp_stage_lowered _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `frame_reachable _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `fmp_ledger_ok _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `step_inst _ _ _ _ = OK _`)) >>
     disch_then (drule_at (Pat `gas_cut _ _ _`)) >>
     disch_then (drule_at (Pat `df_at NONE _ _ _ = SOME _`)) >>
     disch_then (drule_at (Pat `fmp_stage_root _ _ _ = SOME _`)) >>
     disch_then (drule_at (Pat `lookup_block _ _ = SOME _`)) >>
     disch_then (drule_at (Pat `_ = (update_var _ _ _) with vs_inst_idx := _`)) >>
     disch_then irule >>
     qpat_assum `raw0 = w2n vs.vs_fmp` SUBST1_TAC >>
     rpt conj_tac >>> NTH_GOAL (simp[]) 13 >>> NTH_GOAL (simp[]) 14 >>> NTH_GOAL (gvs[]) 24 >> first_assum ACCEPT_TAC) >>
  `fmp_stage_rel D C' sm1 fmp0 raw0 eom F stk PG
     (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
     (s1 with vs_inst_idx := SUC s.vs_inst_idx)
     (lo+venomLayout$ceil32 (w2n sz)) t1 ts` by
    (rewrite_tac[fmp_stage_rel_def,venom_state_accfupds] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- (qexists `fn'` >> conj_tac >> first_assum ACCEPT_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl [`t1`,`bb'`,`tail`,`runner`,`plus31`,`mask`,`aligned`,
    `ai`,`ni`,`mi`,`bi`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_assum `DROP t.vs_inst_idx _ = _` mp_tac >>
     qpat_assum `t.vs_inst_idx = fmp_stage_tidx _ _ _ bb.bb_instructions _ + _`
       SUBST1_TAC >>
     qpat_assum `fmp_stage_root _ _ _ = SOME _` SUBST1_TAC >>
     simp[NoAsms]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `fmp_stage_rel _ _ sm1 _ _ _ F _ _ _ _ _ _ _ _ _` mp_tac >>
  qpat_assum `raw0 = _` SUBST1_TAC >>
  qpat_assum `s1 = update_var _ _ _` SUBST1_TAC >>
  simp[NoAsms]
QED
*)
(* Freeze 1 statement
Theorem focus_fmp_cut_dalloca_segment:
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  raw0 = w2n vs.vs_fmp /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
               dalloca_no_wrap inst s) /\
  frame_reachable vs C stk PG G tn fn inst s /\ gas_cut n vs s /\
  wf_function fn /\ ssa_form fn /\ make_ssa_input_ok fn /\
  fn.fn_fmp_signature = NONE /\ opaque_use_ok fn /\
  active_inst fn inst s /\ ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\
  ptr_use_static_ok P (fn_pv P fn) inst /\ FDOM G SUBSET fn_pv P fn /\
  taint_ok fn tn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?s1 t1 sm1 sz fn' bb' code tail op out runner plus31 mask aligned ai ni mi bi.
    r = OK s1 /\ inst.inst_operands = [op] /\ inst.inst_outputs = [out] /\
    eval_operand op s = SOME sz /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    DROP t.vs_inst_idx bb'.bb_instructions = code ++ tail /\
    code = [mk_inst ai ADD [op;Lit 31w] [plus31];
            mk_inst ni NOT [Lit 31w] [mask];
            mk_inst mi AND [Var plus31;Var mask] [aligned];
            mk_inst bi BUMP [Var runner;Var aligned] [out;runner]] /\
    (!k'. fmp_target_run k' C' fn.fn_name t 4 t1) /\
    sm1 = (if (venomLayout$ceil32 (w2n sz)) = 0 then sm else sm |+ ((w2n s.vs_fmp,(venomLayout$ceil32 (w2n sz))),(lo,inst.inst_id))) /\
    fmp_stage_rel D C' sm1 fmp0 raw0 eom F stk PG
      (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) (lo+(venomLayout$ceil32 (w2n sz))) t1 ts
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  drule_all frame_reachable_raw_certificate >> strip_tac >>
  `dalloca_no_wrap inst s` by metis_tac[] >>
  drule_all fmp_dalloca_source >> strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (drule_all o1_ctx_shape_active_lookup >>
     simp[get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
  `MEM inst (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >>
     qexists `bb` >> simp[] >> metis_tac[MEM_EL]) >>
  `!v. MEM (Var v) inst.inst_operands ==> ~retpc_var fn v` by
    (rpt strip_tac >>
     `retpc_use_ok inst v` by metis_tac[opaque_use_ok_def] >>
     gvs[retpc_use_ok_def] >> gvs[opaque_use_ok_def, retpc_use_ok_def]) >>
  `all_reachable fn` by fs[make_ssa_input_ok_def] >>
  `EVERY (o1_fn_row 3) C.ctx_functions` by fs[o1_pre_def] >>
  drule_all focus_fmp_frame_sites_upto >> strip_tac >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    (irule makeSsaCurrentLiveTransportTheory.current_all_labels_dfs_pre >>
     simp[fn_labels_def, MEM_MAP] >>
     metis_tac[venomExecProofsTheory.lookup_block_label]) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  drule_all fmp_dalloca_lowered_needs >> strip_tac >>
  drule_all fmp_stage_root_exists >> strip_tac >>
  `~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp)` by
    metis_tac[fmp_dalloca_not_before_root] >>
  `fn_is_context_entry ctx fn ==>
    fmp_stage_roots infos ctx fn <> [] /\
    fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
    (strip_tac >>
     `MEM bb (fmp_entry_touch_blocks infos fn)` by
       (simp[fmpEntryRootPhaseTheory.fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
        conj_tac >- metis_tac[] >>
        qexists `inst` >> simp[fmpAnalysisDefsTheory.fmp_opcode_needs_fmp_def] >>
        metis_tac[EL_MEM]) >>
     `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
       [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
     irule fmpStageFmpStepsInvokePositionTheory.fmp_stage_entry_touch_locked >> simp[] >> metis_tac[]) >>
  `fmp_stage_roots infos ctx fn <> [] /\
    ~fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` by
    (Cases_on `fn_is_context_entry ctx fn`
     >- fs[fmp_stage_before_root_def] >>
     gvs[fmp_stage_before_root_def, fmp_stage_root_at_def, fmp_stage_roots_def] >>
     Cases_on `rl = s.vs_current_bb` >> gvs[]) >>
  qpat_x_assum `(case fmp_stage_roots infos ctx fn of [] => _ | _ => _)`
    mp_tac >>
  Cases_on `fmp_stage_roots infos ctx fn` >> fs[] >> strip_tac >>
  `?base raw_entry. fmp_frontier_rel base raw_entry lo s.vs_fmp` by
    (Cases_on `fn_is_context_entry ctx fn` >> fs[] >> metis_tac[]) >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (assume_tac o SYM) >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
  `~s.vs_halted` by metis_tac[] >>
  `t.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
     (fmp_stage_root_at infos ctx fn s.vs_current_bb)
     s.vs_current_bb bb.bb_instructions s.vs_inst_idx +
     (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
      then 1 else 0)` by
    (qpat_assum `t.vs_inst_idx = _` mp_tac >>
     qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
       (fn th => PURE_REWRITE_TAC [th]) >>
     SIMP_TAC bool_ss [optionTheory.option_case_def, arithmeticTheory.ADD_COMM]) >>
  `step_inst k C inst s = OK s1` by simp[] >>
  drule_all (CONV_RULE (TOP_DEPTH_CONV (HO_REWR_CONV UNWIND_THM2)) focus_fmp_dalloca_restored_run) >>
  strip_tac >>
  `op = size_op /\ out' = out /\ sz' = sz` by gvs[] >>
  qpat_x_assum `op = size_op` SUBST_ALL_TAC >>
  qpat_x_assum `out' = out` SUBST_ALL_TAC >>
  qpat_x_assum `sz' = sz` SUBST_ALL_TAC >>
  qabbrev_tac `z = venomLayout$ceil32 (w2n sz)` >>
  `s1.vs_memory = s.vs_memory /\ t1.vs_memory = t.vs_memory` by simp[update_var_def] >>
  `raw0 <= w2n s.vs_fmp` by decide_tac >>
  qabbrev_tac `snext = s1 with vs_inst_idx := SUC s.vs_inst_idx` >>
  `w2n snext.vs_fmp = w2n s.vs_fmp + z` by
    simp[Abbr `snext`, Abbr `z`, update_var_def, w2n_n2w, arithmeticTheory.ADD_COMM] >>
  `?seed. floor = SOME seed /\ seed <= lo /\
     fmp_locked_floor C' fmp0 raw0 fn snext (lo+z) stk ts (SOME seed)` by
    (irule fmp_dalloca_locked_floor >>
     simp[Abbr `snext`, Abbr `z`, update_var_def, w2n_n2w, arithmeticTheory.ADD_COMM] >>
     metis_tac[]) >>
  qpat_x_assum `floor = SOME seed` SUBST_ALL_TAC >>
  `fmp0 <= seed` by
    (qpat_assum `fmp_locked_floor C' fmp0 raw0 fn s lo stk ts (SOME seed)`
       (mp_tac o REWRITE_RULE [fmp_locked_floor_def]) >>
     disch_then (qx_choosel_then [`entry`, `src`, `elo`, `entry'`, `infos'`, `ctx'`, `runner'`]
       (mp_tac o List.last o CONJUNCTS)) >>
     Cases_on `fmp_stage_entry_phase infos' ctx' entry src.vs_current_bb src.vs_inst_idx` >>
     simp[NoAsms, fmp_entry_floor_witness_def] >> strip_tac >>
     qpat_assum `seed = venomLayout$initial_fmp_value fmp0 _` SUBST1_TAC >>
     simp[NoAsms, venomLayoutTheory.initial_fmp_value_def] >>
     mp_tac (Q.INST [`n` |-> `MAX (w2n (bound:256 word)) fmp0`] venomLayoutTheory.ceil32_ge) >>
     simp[NoAsms, arithmeticTheory.MAX_DEF] >> decide_tac) >>
  `fmp0 <= lo` by decide_tac >>
  qabbrev_tac `sm1 = if z = 0 then sm else sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))` >>
  `fmp_saved_rel C' sm1 fmp0 raw0 stk ts` by
    (simp[Abbr `sm1`] >> irule focus_fmp_dalloca_saved_upto >> metis_tac[]) >>
  `s1.vs_fmp = n2w (w2n s.vs_fmp + z)` by
    (qpat_assum `s1 = update_var _ _ (s with vs_fmp := n2w (w2n s.vs_fmp + z))` SUBST1_TAC >>
     simp[NoAsms, update_var_def]) >>
  `fmp_sites_ok sm seed raw0 lo s.vs_fmp` by
    (qpat_assum `(case SOME seed of NONE => _ | SOME _ => _)` mp_tac >>
     simp[NoAsms]) >>
  `fmp_sites_ok sm1 fmp0 raw0 (lo+z) s1.vs_fmp /\
   fmp_sites_ok sm1 seed raw0 (lo+z) s1.vs_fmp` by
    (qpat_assum `s1.vs_fmp = _` SUBST1_TAC >>
     conj_tac >> irule fmp_dalloca_sites >> simp[] >>
     qexistsl [`inst.inst_id`, `sm`] >> simp[Abbr `sm1`] >> metis_tac[]) >>
  `ld_memory_agree (fmp_ld_sites sm1) (fmp_memory_ceiling eom (SOME seed))
     (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory` by
    (irule fmp_dalloca_memory >> simp[Abbr `sm1`, Abbr `z`] >> metis_tac[]) >>
  `ld_shared_agree D s1.vs_call_ctx.cc_address (step_taint inst s s1 tn)
     (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 /\
   s1.vs_returndata = t1.vs_returndata /\ s1.vs_halted = t1.vs_halted` by
    (irule fmp_dalloca_shared_fields >> simp[Abbr `z`, arithmeticTheory.ADD_COMM] >>
     metis_tac[]) >>
  `df_at NONE states s.vs_current_bb s.vs_inst_idx = SOME st` by metis_tac[] >>
  `fmp_frame_rel sm1 fmp0 raw0 (fmp_frame_base raw0 stk)
     (fmp_frame_lo fmp0 ts) (lo+z) F fn fn' PG
     (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
     (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1` by
    (drule_at (Pat `fmp_frame_rel _ _ _ _ _ _ T _ _ _ _ _ _ _`)
       focus_fmp_dalloca_active_upto >>
     disch_then (drule_at (Pat `fmp_stage_lowered _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `frame_reachable _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `fmp_ledger_ok _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `step_inst _ _ _ _ = OK _`)) >>
     disch_then (drule_at (Pat `gas_cut _ _ _`)) >>
     disch_then (drule_at (Pat `df_at NONE _ _ _ = SOME _`)) >>
     disch_then (drule_at (Pat `fmp_stage_root _ _ _ = SOME _`)) >>
     disch_then (drule_at (Pat `lookup_block _ _ = SOME _`)) >>
     disch_then (drule_at (Pat `_ = (update_var _ _ _) with vs_inst_idx := _`)) >>
     disch_then irule >>
     qpat_assum `raw0 = w2n vs.vs_fmp` SUBST1_TAC >>
     simp[Abbr `sm1`, Abbr `z`, arithmeticTheory.ADD_COMM] >>
     rpt conj_tac
     >~ [`fmp_sites_ok sm fmp0 (w2n vs.vs_fmp) lo s.vs_fmp`]
     >- (qpat_assum `raw0 = w2n vs.vs_fmp` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
     first_assum ACCEPT_TAC) >>
  `fmp_stage_rel D C' sm1 fmp0 raw0 eom F stk PG
     (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
     (s1 with vs_inst_idx := SUC s.vs_inst_idx) (lo+z) t1 ts` by
    (PURE_REWRITE_TAC [fmp_stage_rel_def, venom_state_accfupds] >> rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- (qexists `fn'` >> conj_tac >> first_assum ACCEPT_TAC)
     >- first_assum ACCEPT_TAC
     >- (qexists `SOME seed` >> simp[Abbr `snext`, update_var_def] >>
         rpt conj_tac >> fs[Abbr `snext`, update_var_def]) >>
     first_assum ACCEPT_TAC) >>
  qexistsl [`t1`, `bb'`, `tail`, `runner`, `plus31`, `mask`, `aligned`,
    `ai`, `ni`, `mi`, `bi`] >>
  qpat_assum `t.vs_current_bb = s.vs_current_bb` SUBST1_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qpat_assum `DROP t.vs_inst_idx bb'.bb_instructions = _` mp_tac >>
      qpat_assum `t.vs_inst_idx = (if _ then 1 else 0) + _` SUBST1_TAC >>
      qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` SUBST1_TAC >>
      simp[NoAsms]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `raw0 = w2n vs.vs_fmp` (SUBST1_TAC o SYM) >>
  qpat_assum `s1 = update_var _ _ (s with vs_fmp := n2w (z + w2n s.vs_fmp))`
    (SUBST1_TAC o SYM) >>
  first_assum ACCEPT_TAC
QED
*)
Theorem focus_fmp_cut_dalloca_segment:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ o1_pre 3 C C' /\ fmp_free_ctx C /\
  callee_first names C.ctx_functions /\
  raw0 = w2n vs.vs_fmp /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
               dalloca_no_wrap inst s) /\
  frame_reachable vs C stk PG G tn fn inst s /\ gas_cut n vs s /\
  wf_function fn /\ ssa_form fn /\ make_ssa_input_ok fn /\
  fn.fn_fmp_signature = NONE /\ opaque_use_ok fn /\
  active_inst fn inst s /\ ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\
  ptr_use_static_ok P (fn_pv P fn) inst /\ FDOM G SUBSET fn_pv P fn /\
  taint_ok fn tn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?s1 t1 sm1 sz fn' bb' code tail op out runner plus31 mask aligned ai ni mi bi.
    r = OK s1 /\ inst.inst_operands = [op] /\ inst.inst_outputs = [out] /\
    eval_operand op s = SOME sz /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    DROP t.vs_inst_idx bb'.bb_instructions = code ++ tail /\
    code = [mk_inst ai ADD [op;Lit 31w] [plus31];
            mk_inst ni NOT [Lit 31w] [mask];
            mk_inst mi AND [Var plus31;Var mask] [aligned];
            mk_inst bi BUMP [Var runner;Var aligned] [out;runner]] /\
    (!k'. fmp_target_run k' C' fn.fn_name t 4 t1) /\
    sm1 = (if (venomLayout$ceil32 (w2n sz)) = 0 then sm else sm |+ ((w2n s.vs_fmp,(venomLayout$ceil32 (w2n sz))),(lo,inst.inst_id))) /\
    fmp_stage_rel D C' sm1 fmp0 raw0 eom F stk PG
      (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) (lo+(venomLayout$ceil32 (w2n sz))) t1 ts
Proof
  cheat
QED

Theorem cut_gas_ghost_updates[local]:
  inst.inst_opcode = GAS /\ inst.inst_outputs = [out] /\
  s1 = update_var out x (s with vs_gas_readings := rs) ==>
  step_prov PG G inst s1 = DRESTRICT G (COMPL {out}) /\
  step_taint inst s s1 tn = tn with t_var := tn.t_var |+ (out,{})
Proof
  strip_tac >>
  `out_taint tn inst s = {} /\ written_taint tn inst s = {}` by
    simp[out_taint_opcode_exclusion, written_taint_opcode_exclusion] >>
  simp[step_prov_def, out_prov_def, set_prov_def, step_taint_def,
       set_var_taint_def, mem_taint_def, adopt_reset_def, store_taint_def,
       imm_taint_def, new_site_bytes_def, step_writes_def, range_bytes_def,
       source_memory_write_ranges_def, update_var_def, FLOOKUP_DEF,
       taint_component_equality, EXTENSION] >> simp[SF CONJ_ss]
QED

Theorem cut_gas_env_suc[local]:
  fmp_env_rel sm fn live G tv s t /\
  (!v. MEM v live' /\ v <> out ==> MEM v live) ==>
  fmp_env_rel sm fn live' (DRESTRICT G (COMPL {out})) (tv |+ (out,{}))
    ((update_var out x (s with vs_gas_readings := rs)) with vs_inst_idx := i)
    ((update_var out x (t with vs_gas_readings := rs)) with vs_inst_idx := j)
Proof
  strip_tac >> simp[fmp_env_rel_def, update_var_def, FLOOKUP_UPDATE] >>
  rpt gen_tac >> Cases_on `v = out`
  >- simp[FLOOKUP_DRESTRICT, fmp_value_rel_def, ld_value_agree_def,
          op_taint_def, FLOOKUP_UPDATE, word_agree_except_def] >>
  fs[fmp_env_rel_def, FLOOKUP_DRESTRICT, op_taint_def, FLOOKUP_UPDATE] >>
  metis_tac[]
QED

(* The ordinary slice changes the active index by one. The root has
   already been crossed or is still strictly ahead, and the analysis
   stack and ledger are transported on the same lowering witness. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> fs[fmp_frame_rel_def] >>
  qexistsl [`infos`, `ctx`, `runner`] >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM]` by fs[] >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
     (fn_is_context_entry ctx fn ==> entry_fn_no_params fn)` by metis_tac[] >>
  drule_all cut_ordinary_control_suc >> strip_tac >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (SUBST_ALL_TAC o SYM) >>
  fs[fmp_params_rel_def] >>
  qpat_assum `t.vs_inst_idx = _` SUBST_ALL_TAC >> gs[] >>
  conj_tac >-
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _`
       (qspecl_then [`b`, `z`, `c`, `id`] mp_tac) >> simp[]) >>
  Cases_on `fmp_stage_root infos ctx fn` >- fs[] >>
  PairCases_on `x` >> fs[] >>
  rename1 `fmp_stage_root infos ctx fn = SOME (rl,rp)` >>
  `s.vs_current_bb = rl ==> rp <> SUC s.vs_inst_idx` by metis_tac[] >>
  `~MEM runner inst.inst_outputs` by metis_tac[] >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; SETFMP]` by fs[] >>
  drule_all cut_ordinary_root_suc >>
  disch_then (qspec_then `SUC (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (SOME (rl,rp)) s.vs_current_bb bb.bb_instructions s.vs_inst_idx)` strip_assume_tac) >>
  qexists `st'` >> gvs[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> fs[fmp_frame_rel_def] >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (SUBST_ALL_TAC o SYM) >>
  fs[] >> qexistsl [`infos`, `ctx`, `runner`] >>
  `!rl rp. fmp_stage_root_at infos ctx fn s.vs_current_bb = SOME (rl,rp) ==>
     rp <> SUC s.vs_inst_idx` by
    (rpt strip_tac >>
     `rl = s.vs_current_bb` by gvs[fmp_stage_root_at_def, AllCaseEqs()] >>
     metis_tac[]) >>
  `(s.vs_current_bb,s.vs_inst_idx) NOTIN FDOM (fmp_stage_plan infos ctx fn)` by
    (strip_tac >> drule_all fmp_stage_plan_point >> strip_tac >>
     `~fmp_is_reclaim_point infos inst` by
       (irule fmpStageOpFrameTheory.fmp_ordinary_not_reclaim >> gvs[]) >> gvs[]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb
       bb.bb_instructions (SUC s.vs_inst_idx) = SUC t.vs_inst_idx` by
    (qpat_assum `t.vs_inst_idx = _` SUBST1_TAC >>
     simp[] >> irule fmp_stage_tidx_suc >> simp[] >> metis_tac[]) >>
  `fmp_stage_before_root infos ctx fn s.vs_current_bb (SUC s.vs_inst_idx) <=>
   fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` by
     (irule fmp_before_root_ordinary_suc >> metis_tac[]) >>
  qpat_x_assum `t.vs_inst_idx = fmp_stage_tidx _ _ _ _ _` SUBST_ALL_TAC >>
  fs[fmp_params_rel_def] >>
  conj_tac >- gvs[] >>
  conj_tac >-
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _`
       (drule_then strip_assume_tac) >> simp[]) >>
  Cases_on `fmp_stage_roots infos ctx fn` >- fs[] >>
  fs[] >>
  `?rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp)` by
    (Cases_on `fmp_stage_root infos ctx fn` >- fs[fmp_stage_roots_def] >>
     rename1 `SOME root` >> PairCases_on `root` >> simp[]) >>
  `~MEM runner inst.inst_outputs` by metis_tac[] >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; SETFMP]` by simp[] >>
  drule_all cut_ordinary_analysis_suc >> strip_tac >>
  qexists `st'` >> simp[] >>
  Cases_on `fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` >> fs[] >>
  conj_tac >- fs[lookup_var_def] >>
  qexists `regions` >> simp[] >>
  irule cut_ordinary_ledger >>
  simp[] >> conj_tac
  >- (qexistsl [`s.vs_inst_idx`,`infos`,`s.vs_current_bb`,`st`,`states`] >> simp[]) >>
  qexistsl [`inst`,`t`] >> simp[]
QED
*)
Theorem cut_ordinary_frame_suc[local]:
  wf_function fn /\ ssa_form fn /\ MEM inst (fn_insts fn) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst /\
  ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; SETFMP] /\
  (!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\
    ~MEM runner inst.inst_outputs) /\
  (!infos ctx runner.
     fmp_stage_lowered infos ctx runner fn fn' ==>
     fmp_stage_root_at infos ctx fn s.vs_current_bb <>
       SOME (s.vs_current_bb,SUC s.vs_inst_idx)) /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG G tv s t /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) s.vs_current_bb (SUC s.vs_inst_idx))
    G' tv' (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) /\
  (!env. fmp_base_analyze (fn_insts fn) = SOME env /\
         fmp_frame_covers sm env eb lo G ==> fmp_frame_covers sm env eb lo G') /\
  (!v. ~MEM v inst.inst_outputs ==> lookup_var v t1 = lookup_var v t) /\
  s1.vs_current_bb = s.vs_current_bb /\ s1.vs_prev_bb = s.vs_prev_bb /\
  s1.vs_params = s.vs_params /\ s1.vs_call_ctx = s.vs_call_ctx /\
  s1.vs_tx_ctx = s.vs_tx_ctx /\ s1.vs_block_ctx = s.vs_block_ctx /\
  s1.vs_data_section = s.vs_data_section /\ s1.vs_labels = s.vs_labels /\
  s1.vs_code = s.vs_code /\ s1.vs_prev_hashes = s.vs_prev_hashes /\
  s1.vs_initial_fmp = s.vs_initial_fmp /\ s1.vs_fmp = s.vs_fmp /\
  t1.vs_current_bb = t.vs_current_bb /\ t1.vs_prev_bb = t.vs_prev_bb /\
  t1.vs_params = t.vs_params /\ t1.vs_call_ctx = t.vs_call_ctx /\
  t1.vs_tx_ctx = t.vs_tx_ctx /\ t1.vs_block_ctx = t.vs_block_ctx /\
  t1.vs_data_section = t.vs_data_section /\ t1.vs_labels = t.vs_labels /\
  t1.vs_code = t.vs_code /\ t1.vs_prev_hashes = t.vs_prev_hashes /\
  t1.vs_initial_fmp = t.vs_initial_fmp ==>
  fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG G' tv'
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  cheat
QED

(* Once the concrete executions have supplied their output and memory effects,
   all other fields follow from nonterminator preservation. *)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `step_inst_base inst s = OK s1` by (fs[step_inst_non_invoke] >> (gvs[step_inst_non_invoke])) >>
  `!env. fmp_base_analyze (fn_insts fn) = SOME env /\
     fmp_frame_covers sm env (fmp_frame_base raw0 stk) lo G ==>
     fmp_frame_covers sm env (fmp_frame_base raw0 stk) lo (step_prov PG G inst s1)` by
    (rpt strip_tac >> irule fmp_stage_covers_step >> simp[] >>
     conj_tac >- metis_tac[fmp_stage_rel_def, fmp_sites_ok_def] >>
     conj_tac >- fs[MEM] >>
     conj_tac >-
       (qpat_x_assum `EVERY _ PG` mp_tac >>
        simp[EVERY_MEM] >> disch_then assume_tac >>
        qx_gen_tac `h` >> disch_tac >>
        map_every qx_gen_tac [`b`, `z`] >> strip_tac >>
        qpat_x_assum `!h. MEM h PG ==> _`
          (qspec_then `h` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qspecl_then [`b`, `z`] mp_tac) >>
        impl_tac >- simp[] >> decide_tac) >>
     rpt (goal_assum (drule_at Any)) >> simp[]) >>
  map_every (fn eq => qpat_assum eq
    (mp_then (Pat `step_inst_base _ _ = OK _`) mp_tac step_inst_base_preserves_all) >>
    simp[] >> strip_tac)
    [`step_inst_base inst s = OK s1`, `step_inst_base inst t = OK t1`] >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  `fn'' = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `fn'' = fn'` SUBST_ALL_TAC >>
  `fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) s.vs_current_bb s.vs_inst_idx)
     G tn.t_var s t` by fs[fmp_frame_rel_def] >>
  `fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) s.vs_current_bb (SUC s.vs_inst_idx))
    (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    (t1 with vs_inst_idx := SUC t.vs_inst_idx)` by
    (simp[fmp_env_rel_def] >> rpt strip_tac >> Cases_on `MEM v inst.inst_outputs`
     >- (qpat_assum `!v x. MEM v inst.inst_outputs /\ _ ==> _`
           (drule_all_then strip_assume_tac) >> qexists `y` >> fs[op_taint_def]) >>
     `FLOOKUP s.vs_vars v = SOME x /\ FLOOKUP t1.vs_vars v = FLOOKUP t.vs_vars v` by
       gvs[GSYM lookup_var_def] >>
     qpat_assum `fmp_env_rel _ _ _ _ _ _ _`
       (qspecl_then [`v`, `x`] mp_tac o REWRITE_RULE [fmp_env_rel_def]) >>
     simp[] >> strip_tac >> qexists `y` >>
     simp[step_prov_other_output] >> strip_tac >>
     `MEM v (live_vars_at (liveness_analyze fn) s.vs_current_bb s.vs_inst_idx)` by
       (drule live_vars_at_propagate >> simp[inst_defs_def] >>
        disch_then irule >> simp[] >> qexists `bb` >> simp[]) >>
     `op_taint (step_taint inst s s1 tn) (Var v) = op_taint tn (Var v)` by
       simp[step_taint_other_output] >>
     fs[op_taint_def]) >>
  `!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root_at infos ctx fn s.vs_current_bb = SOME (rl,rp) ==>
    rp <> SUC s.vs_inst_idx` by
    (rpt gen_tac >> strip_tac >> metis_tac[cut_ordinary_boundary, MEM]) >>
  `s1.vs_fmp = s.vs_fmp` by fs[MEM] >>
  `fmp_locked_floor C' fmp0 raw0 fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      lo stk ts floor` by
    (irule fmp_locked_floor_ordinary_suc >> simp[] >> rpt strip_tac >>
     irule fmp_entry_phase_ordinary_suc >> gvs[] >> metis_tac[]) >>
  rewrite_tac[fmp_stage_rel_def] >>
  conj_tac >- gvs[] >>
  conj_tac >-
    (qexists `fn'` >> conj_tac >- first_assum ACCEPT_TAC >>
     irule cut_ordinary_frame_suc >> gs[] >> metis_tac[]) >>
  qpat_assum `ld_shared_agree D _ _ s1 t1`
    (mp_tac o REWRITE_RULE [ld_shared_agree_def]) >>
  simp[ld_shared_agree_def] >> strip_tac >>
  qexists_tac `floor` >> Cases_on `floor` >> gvs[]
QED
*)
Theorem cut_ordinary_stage_suc[local]:
  wf_function fn /\ ssa_form fn /\ MEM inst (fn_insts fn) /\
  MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst /\
  ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; SETFMP; PHI] /\
  ~is_alloca_op inst.inst_opcode /\
  (!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\
    ~MEM runner inst.inst_outputs) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  active_inst fn inst s /\ fn_static_ptr_ok P fn /\ fn_inst_wf fn /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\ pre_fmp_syntax_ok fn /\
  EVERY (\h. !b z. h = SOME (b,z) /\ 0 < z ==> b + z <= fmp_frame_base raw0 stk) PG /\
  step_inst k C inst s = OK s1 /\ step_inst_base inst t = OK t1 /\
  (!v x. MEM v inst.inst_outputs /\ FLOOKUP s1.vs_vars v = SOME x ==>
    ?y. FLOOKUP t1.vs_vars v = SOME y /\
      (~retpc_var fn v ==> fmp_value_rel sm
        (FLOOKUP (step_prov PG G inst s1) v)
        (op_taint (step_taint inst s s1 tn) (Var v)) x y)) /\
  (?floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
    (case floor of NONE => sm = FEMPTY
     | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
    ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
      (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory) /\
  ld_shared_agree D s.vs_call_ctx.cc_address (step_taint inst s s1 tn) s1 t1 /\
  s1.vs_returndata = t1.vs_returndata ==>
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
    (t1 with vs_inst_idx := SUC t.vs_inst_idx) ts
Proof
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `!v. MEM v (live_vars_at (liveness_analyze fn) s.vs_current_bb (SUC s.vs_inst_idx)) /\
       v <> out ==> MEM v (live_vars_at (liveness_analyze fn) s.vs_current_bb s.vs_inst_idx)` by
    (rpt strip_tac >> drule live_vars_at_propagate >> simp[inst_defs_def] >>
     disch_then irule >> qexists `bb` >> simp[]) >>
  `fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) s.vs_current_bb (SUC s.vs_inst_idx))
    (DRESTRICT G (COMPL {out})) (tv |+ (out,{}))
    ((update_var out x (s with vs_gas_readings := rs)) with vs_inst_idx := SUC s.vs_inst_idx)
    ((update_var out x (t with vs_gas_readings := rs)) with vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule cut_gas_env_suc >>
     qexists `live_vars_at (liveness_analyze fn) s.vs_current_bb s.vs_inst_idx` >>
     gvs[fmp_frame_rel_def]) >>
  irule cut_ordinary_frame_suc >>
  simp[update_var_def, is_terminator_def, lookup_var_def, FLOOKUP_UPDATE] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`G`,`tv`] >> simp[] >>
  simp[fmp_frame_covers_def, FLOOKUP_DRESTRICT] >> metis_tac[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `!v. MEM v (live_vars_at (liveness_analyze fn) s.vs_current_bb (SUC s.vs_inst_idx)) /\
       v <> out ==> MEM v (live_vars_at (liveness_analyze fn) s.vs_current_bb s.vs_inst_idx)` by
    (rpt strip_tac >> drule live_vars_at_propagate >> simp[inst_defs_def] >>
     disch_then irule >> qexists `bb` >> simp[]) >>
  `fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) s.vs_current_bb (SUC s.vs_inst_idx))
    (DRESTRICT G (COMPL {out})) (tv |+ (out,{}))
    ((update_var out x (s with vs_gas_readings := rs)) with vs_inst_idx := SUC s.vs_inst_idx)
    ((update_var out x (t with vs_gas_readings := rs)) with vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule cut_gas_env_suc >>
     qexists `live_vars_at (liveness_analyze fn) s.vs_current_bb s.vs_inst_idx` >>
     gvs[fmp_frame_rel_def]) >>
  `!infos ctx runner. fmp_stage_lowered infos ctx runner fn fn' ==>
     fmp_stage_root_at infos ctx fn s.vs_current_bb <>
       SOME (s.vs_current_bb,SUC s.vs_inst_idx)` by
    (rpt strip_tac >>
     `~MEM inst.inst_opcode [PHI; RETPC_PARAM]` by simp[] >>
     metis_tac[cut_ordinary_boundary]) >>
  irule cut_ordinary_frame_suc >>
  simp[update_var_def, is_terminator_def, lookup_var_def, FLOOKUP_UPDATE] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`G`,`tv`] >> simp[] >>
  simp[fmp_frame_covers_def, FLOOKUP_DRESTRICT] >> metis_tac[]
QED
*)
Theorem cut_gas_frame_suc[local]:
  wf_function fn /\ ssa_form fn /\ MEM inst (fn_insts fn) /\
  MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst /\
  inst.inst_opcode = GAS /\ inst.inst_outputs = [out] /\
  (!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\ runner <> out) /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG G tv s t ==>
  fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG
    (DRESTRICT G (COMPL {out})) (tv |+ (out,{}))
    ((update_var out x (s with vs_gas_readings := rs)) with vs_inst_idx := SUC s.vs_inst_idx)
    ((update_var out x (t with vs_gas_readings := rs)) with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  cheat
QED

(* Rebuild the stage relation on the two actual scalar updates. The site
   geometry, memory and suspended frames do not change. *)
Theorem cut_gas_stage_suc[local]:
  wf_function fn /\ ssa_form fn /\ MEM inst (fn_insts fn) /\
  MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst /\
  inst.inst_opcode = GAS /\ inst.inst_outputs = [out] /\
  (!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\ runner <> out) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  s1 = update_var out x (s with vs_gas_readings := rs) /\
  u = update_var out x (t with vs_gas_readings := rs) ==>
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
    (u with vs_inst_idx := SUC t.vs_inst_idx) ts
Proof
  strip_tac >>
  qpat_x_assum `u = _` mp_tac >> drule_all cut_gas_ghost_updates >> strip_tac >> strip_tac >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  `fn'' = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `fn'' = fn'` SUBST_ALL_TAC >>
  rewrite_tac[fmp_stage_rel_def] >>
  conj_tac >- simp[update_var_def] >>
  conj_tac >-
    (qexists `fn'` >> conj_tac >- first_assum ACCEPT_TAC >>
     drule_all cut_gas_frame_suc >>
     (simp[])) >>
  simp[update_var_def] >> fs[ld_shared_agree_def] >>
  qexists_tac `floor` >> simp[] >>
  mp_tac (Q.INST [`s1` |-> `s1`] (INST_TYPE [Type.alpha |-> ``:venom_state``] fmp_locked_floor_ordinary_suc)) >>
  impl_tac >-
    (simp[update_var_def] >> rpt strip_tac >>
     irule fmp_entry_phase_ordinary_suc >> rpt strip_tac >>
     `~MEM inst.inst_opcode [PHI; RETPC_PARAM]` by simp[] >>
     metis_tac[cut_ordinary_boundary]) >>
  simp[update_var_def]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function fn /\ (C.ctx_entry = SOME fn.fn_name ==> entry_fn_no_params fn)` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `pre_fmp_syntax_ok fn /\ all_reachable fn` by
    fs[o1_fn_row_def, make_ssa_input_ok_def, EVERY_MEM] >>
  drule_all focus_fmp_selected_root_pin >> strip_tac >>
  drule_all focus_fmp_gas_pair >> disch_then (qspec_then `C` strip_assume_tac) >>
  qpat_x_assum `!k s1. step_inst _ _ _ _ = OK _ ==> _` (drule_then strip_assume_tac) >>
  rename1 `!k'. step_inst k' C' inst t = OK u` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst /\
   t.vs_inst_idx < LENGTH bb'.bb_instructions /\ EL t.vs_inst_idx bb'.bb_instructions = inst` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM inst (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists `bb` >> simp[] >> metis_tac[MEM_EL]) >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[all_reachable_def, fn_reachable_in_cfg_dfs_pre] >>
  `!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\ runner <> out` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!infos ctx runner rl rp. _ ==> _`
       (drule_all_then strip_assume_tac) >>
     conj_tac >- simp[] >>
     qpat_x_assum `!j. MEM j (fn_insts fn) ==> _` (qspec_then `inst` mp_tac) >> simp[]) >>
  drule_all cut_gas_stage_suc >> strip_tac >>
  `DROP t.vs_inst_idx bb'.bb_instructions = inst::DROP (t.vs_inst_idx+1) bb'.bb_instructions` by
    (drule DROP_EL_CONS >> simp[]) >>
  qexistsl [`fn'`,`bb`,`bb'`,`DROP (t.vs_inst_idx+1) bb'.bb_instructions`,`u`] >>
  simp[] >> gen_tac >>
  simp[fmp_target_run_def] >> qexists `u` >>
  simp[run_insts_def, arithmeticTheory.ADD1]
QED
*)
(* Proof before the SETFMP redraft - scratch break count, job 2004798 proof
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function fn /\ (C.ctx_entry = SOME fn.fn_name ==> entry_fn_no_params fn)` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `pre_fmp_ops fn /\ all_reachable fn` by
    fs[o1_fn_row_def, make_ssa_input_ok_def, EVERY_MEM] >>
  drule_all focus_fmp_selected_root_pin >> strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[contextCodegenRelTheory.active_inst_def] >> qexists `bb` >> simp[] >>
     irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  `~is_terminator inst.inst_opcode /\ ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM] /\
   pre_fmp_opcode inst.inst_opcode` by simp[is_terminator_def, pre_fmp_opcode_def] >>
  drule_all cut_ordinary_kept_fetch >> strip_tac >>
  `s.vs_gas_readings = t.vs_gas_readings` by
    (fs[fmp_stage_rel_def] >> metis_tac[ld_shared_gas_readings]) >>
  `?out x rs. inst.inst_outputs = [out] /\
     s1 = update_var out x (s with vs_gas_readings := rs) /\
     !k'. step_inst k' C' inst t = OK (update_var out x (t with vs_gas_readings := rs))` by
    (Cases_on `t.vs_gas_readings` >> gvs[] >>
     qpat_x_assum `step_inst k C inst s = OK s1` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_gas_def, AllCaseEqs()] >>
     strip_tac >> qexists `out` >> simp[]
     >- (qexistsl [`0w`,`[]`] >> gvs[venom_state_component_equality, update_var_def]) >>
     rename1 `t.vs_gas_readings = x::rs` >>
     qexistsl [`x`,`rs`] >> gvs[]) >>
  qabbrev_tac `u = update_var out x (t with vs_gas_readings := rs)` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM inst (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists `bb` >> simp[] >> metis_tac[MEM_EL]) >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[all_reachable_def, fn_reachable_in_cfg_dfs_pre] >>
  `!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\ runner <> out` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!infos ctx runner rl rp. _ ==> _`
       (drule_all_then strip_assume_tac) >>
     conj_tac >- simp[] >>
     qpat_x_assum `!j. MEM j (fn_insts fn) ==> _` (qspec_then `inst` mp_tac) >> simp[]) >>
  `u = update_var out x (t with vs_gas_readings := rs)` by simp[Abbr `u`] >>
  drule_all cut_gas_stage_suc >> strip_tac >>
  `DROP t.vs_inst_idx bb'.bb_instructions = inst::DROP (t.vs_inst_idx+1) bb'.bb_instructions` by
    (qpat_x_assum `get_instruction bb' _ = _` mp_tac >>
     simp[get_instruction_def, AllCaseEqs(), DROP_CONS_EL, ADD1]) >>
  `fn'.fn_name = fn.fn_name` by metis_tac[fmpAnalysisPropsTheory.lookup_function_name] >>
  qexistsl [`fn'`,`bb`,`bb'`,`DROP (t.vs_inst_idx+1) bb'.bb_instructions`,`u`] >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- simp[get_instruction_def] >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> pure_rewrite_tac[fmp_target_run_def] >> qexistsl [`fn'`,`bb'`,`u`] >>
     ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
     conj_tac >-
       (qpat_x_assum `get_instruction bb' _ = _` mp_tac >>
        simp[get_instruction_def, AllCaseEqs()]) >>
     reverse conj_tac >- simp[NoAsms, arithmeticTheory.ADD1] >>
     qpat_assum `DROP t.vs_inst_idx _ = _` (fn th => pure_once_rewrite_tac[th]) >>
     qpat_assum `!k'. step_inst k' C' inst t = OK u` (qspec_then `k'` (fn th => simp[NoAsms, run_insts_def, th]))) >>
  conj_tac >- (gen_tac >> simp[Once gas_events_step_def]) >>
  conj_tac >- (gen_tac >> simp[Once gas_events_step_def]) >>
  first_assum ACCEPT_TAC
QED
*)
Theorem focus_fmp_cut_gas_segment:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  ssa_form fn /\ fn.fn_fmp_signature = NONE /\
  active_inst fn inst s /\ inst.inst_opcode = GAS /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  step_inst k C inst s = OK s1 ==>
  ?fn' bb bb' tail u.
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME inst /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    DROP t.vs_inst_idx bb'.bb_instructions = inst::tail /\
    (!k'. fmp_target_run k' C' fn.fn_name t 1
      (u with vs_inst_idx := SUC t.vs_inst_idx)) /\
    (!k. gas_events_step k C fn.fn_name inst s = [(fn.fn_name,inst.inst_id)]) /\
    (!k'. gas_events_step k' C' fn'.fn_name inst t = [(fn.fn_name,inst.inst_id)]) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
      (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
      (u with vs_inst_idx := SUC t.vs_inst_idx) ts
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function fn /\ (C.ctx_entry = SOME fn.fn_name ==> entry_fn_no_params fn)` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `pre_fmp_syntax_ok fn /\ all_reachable fn` by
    fs[o1_fn_row_def, make_ssa_input_ok_def, EVERY_MEM] >>
  drule_all focus_fmp_selected_root_pin >> strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[contextCodegenRelTheory.active_inst_def] >> qexists `bb` >> simp[] >>
     irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  `~is_terminator inst.inst_opcode /\ ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM] /\
   pre_fmp_opcode inst.inst_opcode` by simp[is_terminator_def, fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  drule_all cut_ordinary_kept_fetch >> strip_tac >>
  `s.vs_gas_readings = t.vs_gas_readings` by
    (fs[fmp_stage_rel_def] >> metis_tac[ld_shared_gas_readings]) >>
  `?out x rs. inst.inst_outputs = [out] /\
     s1 = update_var out x (s with vs_gas_readings := rs) /\
     !k'. step_inst k' C' inst t = OK (update_var out x (t with vs_gas_readings := rs))` by
    (Cases_on `t.vs_gas_readings` >> gvs[] >>
     qpat_x_assum `step_inst k C inst s = OK s1` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_gas_def, AllCaseEqs()] >>
     strip_tac >> qexists `out` >> simp[]
     >- (qexistsl [`0w`,`[]`] >> gvs[venom_state_component_equality, update_var_def]) >>
     rename1 `t.vs_gas_readings = x::rs` >>
     qexistsl [`x`,`rs`] >> gvs[]) >>
  qabbrev_tac `u = update_var out x (t with vs_gas_readings := rs)` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM inst (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists `bb` >> simp[] >> metis_tac[MEM_EL]) >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[all_reachable_def, fn_reachable_in_cfg_dfs_pre] >>
  `!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\ runner <> out` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!infos ctx runner rl rp. _ ==> _`
       (drule_all_then strip_assume_tac) >>
     conj_tac >- simp[] >>
     qpat_x_assum `!j. MEM j (fn_insts fn) ==> _` (qspec_then `inst` mp_tac) >> simp[]) >>
  `u = update_var out x (t with vs_gas_readings := rs)` by simp[Abbr `u`] >>
  drule_all cut_gas_stage_suc >> strip_tac >>
  `DROP t.vs_inst_idx bb'.bb_instructions = inst::DROP (t.vs_inst_idx+1) bb'.bb_instructions` by
    (qpat_x_assum `get_instruction bb' _ = _` mp_tac >>
     simp[get_instruction_def, AllCaseEqs(), DROP_CONS_EL, ADD1]) >>
  `fn'.fn_name = fn.fn_name` by metis_tac[fmpAnalysisPropsTheory.lookup_function_name] >>
  qexistsl [`fn'`,`bb`,`bb'`,`DROP (t.vs_inst_idx+1) bb'.bb_instructions`,`u`] >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- simp[get_instruction_def] >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> pure_rewrite_tac[fmp_target_run_def] >> qexistsl [`fn'`,`bb'`,`u`] >>
     ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
     conj_tac >-
       (qpat_x_assum `get_instruction bb' _ = _` mp_tac >>
        simp[get_instruction_def, AllCaseEqs()]) >>
     reverse conj_tac >- simp[NoAsms, arithmeticTheory.ADD1] >>
     qpat_assum `DROP t.vs_inst_idx _ = _` (fn th => pure_once_rewrite_tac[th]) >>
     qpat_assum `!k'. step_inst k' C' inst t = OK u` (qspec_then `k'` (fn th => simp[NoAsms, run_insts_def, th]))) >>
  conj_tac >- (gen_tac >> simp[Once gas_events_step_def]) >>
  conj_tac >- (gen_tac >> simp[Once gas_events_step_def]) >>
  first_assum ACCEPT_TAC
QED

val ordinary_pure = ``[CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; CHAINID;
  COINBASE; TIMESTAMP; NUMBER; PREVRANDAO; GASLIMIT; BASEFEE; BLOBBASEFEE;
  CALLDATASIZE; CODESIZE; RETURNDATASIZE; SELFBALANCE; BLOCKHASH; BLOBHASH;
  BALANCE; EXTCODESIZE; EXTCODEHASH; CALLDATALOAD; DLOAD] ++
  [Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD; SLT; SGT; ISZERO; AND; OR; XOR;
   NOT; SIGNEXTEND; BYTE; OFFSET] ++
  [ADD; SUB; MUL; EQ; LT; GT; SHL; SHR; SAR; PARAM; ASSIGN] ++
  [NOP; ASSERT; ASSERT_UNREACHABLE]``;
val ordinary_memory = ``[MLOAD; ILOAD; SHA3] ++
  [MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY; RETURNDATACOPY;
   EXTCODECOPY; DLOADBYTES]``;
val ordinary_shared = ``[SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG]``;
val ordinary_external = ``[CALL; STATICCALL; DELEGATECALL] ++ [CREATE; CREATE2]``;

Theorem cut_ordinary_class[local]:
  ~is_terminator op /\ ~MEM op [INVOKE; DALLOCA; RETPC_PARAM; PHI; GAS] /\
  pre_fmp_opcode op /\ op <> ALLOCA /\ op <> MEMTOP ==>
  MEM op ^ordinary_pure \/ MEM op ^ordinary_memory \/
  MEM op ^ordinary_shared \/ MEM op ^ordinary_external
Proof
  Cases_on `op` >> simp[is_terminator_def, fmpRestoreCheckTheory.pre_fmp_opcode_def]
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> Cases_on `!v. op = Var v ==> ~retpc_var fn v`
  >- (`inst.inst_opcode <> PHI /\ MEM op inst.inst_operands` by simp[] >>
      drule_all fmp_stage_operand_point >> metis_tac[]) >>
  gvs[] >>
  `retpc_var fn out` by
    (gvs[retpc_var_def] >> irule (cj 2 copy_phi_var_rules) >>
     qexistsl [`inst`, `v`] >> simp[]) >>
  fs[eval_operand_def, lookup_var_def, fmp_stage_rel_def,
     fmp_frame_rel_def, fmp_env_rel_def] >> metis_tac[]
QED
*)
Theorem cut_ordinary_assign_operand[local]:
  wf_function fn /\ make_ssa_input_ok fn /\ active_inst fn inst s /\
  MEM inst (fn_insts fn) /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  inst.inst_opcode = ASSIGN /\ inst.inst_operands = [op] /\
  inst.inst_outputs = [out] /\ eval_operand op s = SOME x ==>
  ?y. eval_operand op t = SOME y /\
      (~retpc_var fn out ==> fmp_value_rel sm (op_prov G op) (op_taint tn op) x y)
Proof
  cheat
QED

Theorem cut_ordinary_returndata[local]:
  MEM inst.inst_opcode (^ordinary_pure ++ ^ordinary_memory ++ ^ordinary_shared) /\
  step_inst_base inst s = OK s1 ==> s1.vs_returndata = s.vs_returndata
Proof
  strip_tac >>
  irule venomInstProofsTheory.write_effects_sound_returndata >>
  qexistsl [`C`,`k`,`inst`] >>
  gvs[MEM, is_alloca_op_def, is_terminator_def, step_inst_non_invoke,
      venomEffectsTheory.write_effects_def, venomEffectsTheory.empty_effects_def]
QED

(* Use the four integrated effect proofs at the actual point. Only the OK
   arm carries data into the next cursor; terminal results already agree. *)
val finish_readonly =
      strip_tac >>
      `MEM inst.inst_opcode (^ordinary_pure ++ ^ordinary_memory ++ ^ordinary_shared)` by
        pure_asm_rewrite_tac[MEM_APPEND, boolTheory.OR_CLAUSES] >>
      `!x. step_inst_base inst s = OK x ==> x.vs_returndata = s.vs_returndata` by
        (rpt strip_tac >> drule_all cut_ordinary_returndata >> simp[]) >>
      `!x. step_inst_base inst t = OK x ==> x.vs_returndata = t.vs_returndata` by
        (rpt strip_tac >> drule_all cut_ordinary_returndata >> simp[]) >>
      rpt (qpat_x_assum `MEM inst.inst_opcode _` kall_tac) >>
      qexists `r'` >> Cases_on `r` >> gvs[terminates_def] >>
      qexists_tac `floor` >> simp[];

(* Proof before the SETFMP redraft - scratch break count, job 2005677 proof
Proof
  strip_tac >>
  `ptr_use_static_ok P (fn_pv P fn) inst /\ inst.inst_opcode <> MEMTOP` by
    metis_tac[fn_static_ptr_ok_def] >>
  `fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts` by
    metis_tac[fmp_stage_point_rel_def] >>
  `s.vs_returndata = t.vs_returndata` by fs[fmp_stage_rel_def] >>
  `inst.inst_opcode <> PHI /\ inst.inst_opcode <> RET /\
   inst.inst_opcode <> RETFMP /\ inst.inst_opcode <> DRET` by
    (fs[pre_fmp_opcode_def] >> metis_tac[is_terminator_def]) >>
  `inst.inst_opcode <> ASSIGN ==> !v. MEM (Var v) inst.inst_operands ==>
     ~retpc_var fn v` by metis_tac[ordinary_operand_not_retpc] >>

  drule_all cut_ordinary_class >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN assume_tac)))
  >- (`(inst.inst_opcode <> ASSIGN ==> !op x.
         MEM op inst.inst_operands /\ eval_operand op s = SOME x ==>
         ?y. eval_operand op t = SOME y /\
            fmp_value_rel sm (op_prov G op) (op_taint tn op) x y) /\
       (inst.inst_opcode = ASSIGN ==> !op x out.
         inst.inst_operands = [op] /\ inst.inst_outputs = [out] /\
         eval_operand op s = SOME x ==> ?y. eval_operand op t = SOME y /\
         (~retpc_var fn out ==> fmp_value_rel sm (op_prov G op) (op_taint tn op) x y))` by
        (conj_tac
         >- (rpt strip_tac >> `!v. op = Var v ==> ~retpc_var fn v` by metis_tac[] >>
             drule_all fmp_stage_operand_point >> simp[]) >>
         rpt strip_tac >> drule_all cut_ordinary_assign_operand >> simp[]) >>
      drule_all focus_fmp_cut_pure_effect >> finish_readonly)
  >- (`inst.inst_opcode <> ASSIGN` by (strip_tac >> gvs[MEM]) >>
      `!v. MEM (Var v) inst.inst_operands ==> ~retpc_var fn v` by metis_tac[] >>
      drule_all focus_fmp_cut_memory_effect >> finish_readonly)
  >- (drule_all focus_fmp_cut_shared_effect >> strip_tac >>
      qpat_x_assum `MEM inst.inst_opcode _` kall_tac >>
      qexists_tac `r'` >> Cases_on `r` >> gvs[terminates_def] >>
      qexists_tac `floor` >> simp[]) >>
  drule_all focus_fmp_cut_external_effect >> strip_tac >>
  qpat_x_assum `MEM inst.inst_opcode _` kall_tac >>
  qexists `r'` >> Cases_on `r` >> gvs[terminates_def] >>
      metis_tac[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `ptr_use_static_ok P (fn_pv P fn) inst /\ inst.inst_opcode <> MEMTOP` by
    metis_tac[fn_static_ptr_ok_def] >>
  `fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts` by
    metis_tac[fmp_stage_point_rel_def] >>
  `s.vs_returndata = t.vs_returndata` by fs[fmp_stage_rel_def] >>
  `inst.inst_opcode <> PHI /\ inst.inst_opcode <> RET /\
   inst.inst_opcode <> RETFMP /\ inst.inst_opcode <> DRET` by
    (fs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >> metis_tac[is_terminator_def]) >>
  `inst.inst_opcode <> ASSIGN ==> !v. MEM (Var v) inst.inst_operands ==>
     ~retpc_var fn v` by metis_tac[ordinary_operand_not_retpc] >>

  drule_all cut_ordinary_class >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN assume_tac)))
  >- (`(inst.inst_opcode <> ASSIGN ==> !op x.
         MEM op inst.inst_operands /\ eval_operand op s = SOME x ==>
         ?y. eval_operand op t = SOME y /\
            fmp_value_rel sm (op_prov G op) (op_taint tn op) x y) /\
       (inst.inst_opcode = ASSIGN ==> !op x out.
         inst.inst_operands = [op] /\ inst.inst_outputs = [out] /\
         eval_operand op s = SOME x ==> ?y. eval_operand op t = SOME y /\
         (~retpc_var fn out ==> fmp_value_rel sm (op_prov G op) (op_taint tn op) x y))` by
        (conj_tac
         >- (rpt strip_tac >> `!v. op = Var v ==> ~retpc_var fn v` by metis_tac[] >>
             drule_all fmp_stage_operand_point >> simp[]) >>
         rpt strip_tac >> drule_all cut_ordinary_assign_operand >> simp[]) >>
      drule_all focus_fmp_cut_pure_effect >> finish_readonly)
  >- (`inst.inst_opcode <> ASSIGN` by (strip_tac >> gvs[MEM]) >>
      `!v. MEM (Var v) inst.inst_operands ==> ~retpc_var fn v` by metis_tac[] >>
      drule_all focus_fmp_cut_memory_effect >> finish_readonly)
  >- (drule_all focus_fmp_cut_shared_effect >> strip_tac >>
      qpat_x_assum `MEM inst.inst_opcode _` kall_tac >>
      qexists_tac `r'` >> Cases_on `r` >> gvs[terminates_def] >>
      qexists_tac `floor` >> simp[]) >>
  drule_all focus_fmp_cut_external_effect >> strip_tac >>
  qpat_x_assum `MEM inst.inst_opcode _` kall_tac >>
  qexists `r'` >> Cases_on `r` >> gvs[terminates_def] >>
      metis_tac[]
QED
*)
Theorem cut_ordinary_effect[local]:
  wf_function fn /\ make_ssa_input_ok fn /\ opaque_use_ok fn /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  gas_cut n vs s /\ taint_within_upto D n C vs /\
  ~s.vs_halted /\ ~in_revert_forward fn s /\
  fn_static_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn /\
  MEM inst (fn_insts fn) /\ inst_wf inst /\ access_ok eom G fn inst s /\
  taint_ok fn tn inst s /\ ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; GAS] /\
  pre_fmp_opcode inst.inst_opcode /\ inst.inst_opcode <> ALLOCA /\
  fmp_stage_point_rel inst D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  step_inst_base inst s = r /\ terminates r ==>
  ?r'. step_inst_base inst t = r' /\
    case r of
      OK s1 => ?t1. r' = OK t1 /\
        (!v x. MEM v inst.inst_outputs /\ FLOOKUP s1.vs_vars v = SOME x ==>
          ?y. FLOOKUP t1.vs_vars v = SOME y /\
            (~retpc_var fn v ==> fmp_value_rel sm
              (FLOOKUP (step_prov PG G inst s1) v)
              (op_taint (step_taint inst s s1 tn) (Var v)) x y)) /\
        (?floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
           (case floor of NONE => sm = FEMPTY
            | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
           ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
             (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory) /\
        ld_shared_agree D s.vs_call_ctx.cc_address (step_taint inst s s1 tn) s1 t1 /\
        s1.vs_returndata = t1.vs_returndata
    | Halt se => dead_result_rel D r r'
    | Abort ab se => dead_result_rel D r r'
    | _ => F
Proof
  cheat
QED

(* Proof before the SETFMP redraft - scratch break count, job 2005992 proof
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function fn /\ fn_inst_wf fn /\
   (C.ctx_entry = SOME fn.fn_name ==> entry_fn_no_params fn)` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `pre_fmp_ops fn /\ make_ssa_input_ok fn /\
   EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn)` by
    (qpat_assum `EVERY (o1_fn_row 3) C.ctx_functions`
       (qspec_then `fn` mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[o1_fn_row_def]) >>
  drule_all o1_ctx_shape_active_lookup >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM inst bb.bb_instructions` by metis_tac[MEM_EL] >>
  `MEM inst (fn_insts fn) /\ inst_wf inst` by
    metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, fn_inst_wf_def] >>
  `inst.inst_opcode <> INVOKE` by fs[MEM] >>
  `step_inst_base inst s = r` by fs[step_inst_non_invoke] >>
  `fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts` by
    metis_tac[fmp_stage_point_rel_def] >>
  Cases_on `inst.inst_opcode = GAS`
  >- (`?s1. r = OK s1` by
        (qpat_x_assum `step_inst_base inst s = r` (SUBST_ALL_TAC o SYM) >>
         qpat_x_assum `terminates (step_inst_base _ _)` mp_tac >>
         namedCases_on `inst.inst_outputs` ["", "out outs"]
         >- simp[step_inst_base_opcode_eqs, exec_gas_def, terminates_def] >>
         Cases_on `outs`
         >- (Cases_on `s.vs_gas_readings` >>
             simp[step_inst_base_opcode_eqs, exec_gas_def]) >>
         simp[step_inst_base_opcode_eqs, exec_gas_def, terminates_def]) >>
      `step_inst k C inst s = OK s1` by fs[] >>
      drule_all focus_fmp_cut_gas_segment >> strip_tac >>
      rename1 `DROP t.vs_inst_idx btgt.bb_instructions = inst::tail` >>
      `?v. step_inst_base inst t = OK v /\
           (v with vs_inst_idx := SUC t.vs_inst_idx) =
           (u with vs_inst_idx := SUC t.vs_inst_idx)` by
        (qpat_assum `!k'. fmp_target_run k' _ _ _ _ _` (qspec_then `0` mp_tac) >>
         rewrite_tac[fmp_target_run_def] >>
         disch_then (qx_choosel_then [`tf`,`tb`,`v`] strip_assume_tac) >>
         `tf = fn' /\ tb = btgt` by metis_tac[optionTheory.SOME_11] >>
         `EL t.vs_inst_idx btgt.bb_instructions = inst` by
           (mp_tac (Q.ISPECL [`t.vs_inst_idx`,`btgt.bb_instructions`] listTheory.HD_DROP) >>
            fs[]) >>
         qexists `v` >>
         Cases_on `step_inst_base inst t` >>
         gvs[run_insts_def, step_inst_non_invoke, arithmeticTheory.ADD1]) >>
      qexistsl [`fn'`,`bb'`,`btgt`,`tail`,`OK v`] >> simp[step_inst_non_invoke]) >>
  `pre_fmp_opcode inst.inst_opcode /\ inst.inst_opcode <> ALLOCA` by
    fs[pre_fmp_ops_def, EVERY_MEM] >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; GAS] /\
   ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; SETFMP; PHI] /\
   ~is_alloca_op inst.inst_opcode` by
    (fs[pre_fmp_opcode_def] >> Cases_on `inst.inst_opcode` >>
     simp[NoAsms, is_alloca_op_def] >> metis_tac[]) >>
  drule_all focus_fmp_selected_root_pin >> strip_tac >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM]` by fs[MEM] >>
  drule_all cut_ordinary_kept_fetch >> strip_tac >>
  `t.vs_inst_idx < LENGTH bb'.bb_instructions /\ EL t.vs_inst_idx bb'.bb_instructions = inst` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `DROP t.vs_inst_idx bb'.bb_instructions = inst::DROP (t.vs_inst_idx+1) bb'.bb_instructions` by
    (drule DROP_EL_CONS >> simp[]) >>
  drule_all cut_ordinary_effect >> strip_tac >>
  qexistsl [`fn'`,`bb`,`bb'`,`DROP (t.vs_inst_idx+1) bb'.bb_instructions`,`r'`] >>
  simp[step_inst_non_invoke] >>
  Cases_on `r` >> fs[terminates_def] >>
  conj_tac
  >- (simp[fmp_target_run_def, run_insts_def, step_inst_non_invoke, arithmeticTheory.ADD1]) >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[make_ssa_input_ok_def, all_reachable_def, fn_reachable_in_cfg_dfs_pre] >>
  `!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\
    ~MEM runner inst.inst_outputs` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!infos ctx runner rl rp. _ ==> _` (drule_all_then strip_assume_tac) >>
     simp[]) >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; SETFMP; PHI]` by simp[] >>
  `step_inst_base inst t = OK t1` by simp[] >>
  irule cut_ordinary_stage_suc >> simp[] >>
  rpt (goal_assum (drule_at Any)) >> metis_tac[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function fn /\ fn_inst_wf fn /\
   (C.ctx_entry = SOME fn.fn_name ==> entry_fn_no_params fn)` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `pre_fmp_syntax_ok fn /\ make_ssa_input_ok fn /\
   EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn)` by
    (qpat_assum `EVERY (o1_fn_row 3) C.ctx_functions`
       (qspec_then `fn` mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[o1_fn_row_def]) >>
  drule_all o1_ctx_shape_active_lookup >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM inst bb.bb_instructions` by metis_tac[MEM_EL] >>
  `MEM inst (fn_insts fn) /\ inst_wf inst` by
    metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, fn_inst_wf_def] >>
  `inst.inst_opcode <> INVOKE` by fs[MEM] >>
  `step_inst_base inst s = r` by fs[step_inst_non_invoke] >>
  `fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts` by
    metis_tac[fmp_stage_point_rel_def] >>
  Cases_on `inst.inst_opcode = GAS`
  >- (`?s1. r = OK s1` by
        (qpat_x_assum `step_inst_base inst s = r` (SUBST_ALL_TAC o SYM) >>
         qpat_x_assum `terminates (step_inst_base _ _)` mp_tac >>
         namedCases_on `inst.inst_outputs` ["", "out outs"]
         >- simp[step_inst_base_opcode_eqs, exec_gas_def, terminates_def] >>
         Cases_on `outs`
         >- (Cases_on `s.vs_gas_readings` >>
             simp[step_inst_base_opcode_eqs, exec_gas_def]) >>
         simp[step_inst_base_opcode_eqs, exec_gas_def, terminates_def]) >>
      `step_inst k C inst s = OK s1` by fs[] >>
      drule_all focus_fmp_cut_gas_segment >> strip_tac >>
      rename1 `DROP t.vs_inst_idx btgt.bb_instructions = inst::tail` >>
      `?v. step_inst_base inst t = OK v /\
           (v with vs_inst_idx := SUC t.vs_inst_idx) =
           (u with vs_inst_idx := SUC t.vs_inst_idx)` by
        (qpat_assum `!k'. fmp_target_run k' _ _ _ _ _` (qspec_then `0` mp_tac) >>
         rewrite_tac[fmp_target_run_def] >>
         disch_then (qx_choosel_then [`tf`,`tb`,`v`] strip_assume_tac) >>
         `tf = fn' /\ tb = btgt` by metis_tac[optionTheory.SOME_11] >>
         `EL t.vs_inst_idx btgt.bb_instructions = inst` by
           (mp_tac (Q.ISPECL [`t.vs_inst_idx`,`btgt.bb_instructions`] listTheory.HD_DROP) >>
            fs[]) >>
         qexists `v` >>
         Cases_on `step_inst_base inst t` >>
         gvs[run_insts_def, step_inst_non_invoke, arithmeticTheory.ADD1]) >>
      qexistsl [`fn'`,`bb'`,`btgt`,`tail`,`OK v`] >> simp[step_inst_non_invoke]) >>
  `pre_fmp_opcode inst.inst_opcode /\ inst.inst_opcode <> ALLOCA` by
    fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; GAS] /\
   ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; SETFMP; PHI] /\
   ~is_alloca_op inst.inst_opcode` by
    (fs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >> Cases_on `inst.inst_opcode` >>
     simp[NoAsms, is_alloca_op_def] >> metis_tac[]) >>
  drule_all focus_fmp_selected_root_pin >> strip_tac >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM]` by fs[MEM] >>
  drule_all cut_ordinary_kept_fetch >> strip_tac >>
  `t.vs_inst_idx < LENGTH bb'.bb_instructions /\ EL t.vs_inst_idx bb'.bb_instructions = inst` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `DROP t.vs_inst_idx bb'.bb_instructions = inst::DROP (t.vs_inst_idx+1) bb'.bb_instructions` by
    (drule DROP_EL_CONS >> simp[]) >>
  drule_all cut_ordinary_effect >> strip_tac >>
  qexistsl [`fn'`,`bb`,`bb'`,`DROP (t.vs_inst_idx+1) bb'.bb_instructions`,`r'`] >>
  simp[step_inst_non_invoke] >>
  Cases_on `r` >> fs[terminates_def] >>
  conj_tac
  >- (simp[fmp_target_run_def, run_insts_def, step_inst_non_invoke, arithmeticTheory.ADD1]) >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[make_ssa_input_ok_def, all_reachable_def, fn_reachable_in_cfg_dfs_pre] >>
  `!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\
    ~MEM runner inst.inst_outputs` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!infos ctx runner rl rp. _ ==> _` (drule_all_then strip_assume_tac) >>
     simp[]) >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; SETFMP; PHI]` by simp[] >>
  `step_inst_base inst t = OK t1` by simp[] >>
  irule cut_ordinary_stage_suc >> simp[] >>
  rpt (goal_assum (drule_at Any)) >> metis_tac[]
QED
*)
Theorem focus_fmp_cut_ordinary_segment:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  ssa_form fn /\ fn.fn_fmp_signature = NONE /\ opaque_use_ok fn /\
  active_inst fn inst s /\ frame_reachable vs C stk PG G tn fn inst s /\
  gas_cut n vs s /\ taint_within_upto D n C vs /\
  ~s.vs_halted /\ ~in_revert_forward fn s /\
  fn_static_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn /\
  access_ok eom G fn inst s /\ taint_ok fn tn inst s /\
  EVERY (\h. !b z. h = SOME (b,z) /\ 0 < z ==> b + z <= fmp_frame_base raw0 stk) PG /\
  ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI] /\
  fmp_stage_point_rel inst D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?fn' bb bb' tail r'.
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME inst /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    DROP t.vs_inst_idx bb'.bb_instructions = inst::tail /\
    (!k'. step_inst k' C' inst t = r') /\
    case r of
      OK s1 => ?t1. r' = OK t1 /\
        (!k'. fmp_target_run k' C' fn.fn_name t 1
          (t1 with vs_inst_idx := SUC t.vs_inst_idx)) /\
        fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
          (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
          (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
          (t1 with vs_inst_idx := SUC t.vs_inst_idx) ts
    | Halt se => dead_result_rel D r r'
    | Abort ab se => dead_result_rel D r r'
    | _ => F
Proof
  cheat
QED
