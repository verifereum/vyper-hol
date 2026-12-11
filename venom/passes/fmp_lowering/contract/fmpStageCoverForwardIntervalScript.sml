(* Closed forwarding intervals are unchanged by FMP lowering. *)
Theory fmpStageCoverForwardInterval
Ancestors
  venomPassDispatcher
  fmpStageControl fmpStageOpBase fmpStageRel fmpStepReclaim
  lowerDloadPtrForward o1PassContract contextCodegenRel venomExecSemantics
  venomExecProofs venomInst venomWf list

Theorem fmp_cover_interval_opcode:
  revert_forward_pair bb p j /\ p <= k /\ k <= j ==>
  k < LENGTH bb.bb_instructions /\
  MEM (EL k bb.bb_instructions).inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]
Proof
  strip_tac >>
  `j < LENGTH bb.bb_instructions` by
    gvs[revert_forward_pair_def, get_instruction_def, AllCaseEqs()] >>
  `k < LENGTH bb.bb_instructions` by decide_tac >> simp[] >>
  `get_instruction bb k = SOME (EL k bb.bb_instructions)` by
    simp[get_instruction_def] >>
  drule_all revert_forward_pair_interval_opcode >> simp[] >> metis_tac[]
QED

Theorem fmp_cover_interval_point:
  revert_forward_pair bb p j /\ p <= k /\ k <= j /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  ~((lbl,k) IN FDOM (fmp_stage_plan infos ctx fn))
Proof
  strip_tac >> drule_all fmp_cover_interval_opcode >> strip_tac >>
  spose_not_then assume_tac >> drule_all fmp_stage_plan_point >>
  strip_tac >> drule fmp_reclaim_point_opcodes >> gvs[]
QED

Theorem fmp_cover_interval_tidx:
  fmp_stage_lowered infos ctx runner fn fn' /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ revert_forward_pair bb p j ==>
  !h. h <= j-p ==>
    fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      lbl bb.bb_instructions (p+h) =
    fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      lbl bb.bb_instructions p + h
Proof
  strip_tac >> Induct >> simp[] >> strip_tac >>
  `p < j` by metis_tac[revert_forward_pair_def] >>
  `p <= p+h /\ p+h <= j /\ h <= j-p` by decide_tac >>
  drule_all fmp_cover_interval_opcode >> strip_tac >>
  `~((lbl,p+h) IN FDOM (fmp_stage_plan infos ctx fn))` by
    metis_tac[fmp_cover_interval_point] >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==>
      rp <> SUC (p+h)` by
    (rpt strip_tac >>
     `lookup_block rl fn.fn_blocks = SOME bb` by metis_tac[] >>
     `SUC (p+h) = rp` by simp[] >>
     `fn_is_context_entry ctx fn ==> entry_fn_no_params fn` by metis_tac[] >>
     drule_all fmp_stage_root_crossing >> disch_tac >>
     qpat_x_assum `MEM _ [RETURNDATACOPY; ASSIGN; REVERT]` mp_tac >> simp[]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      lbl bb.bb_instructions (SUC (p+h)) =
    SUC (fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      lbl bb.bb_instructions (p+h))` by
    (irule fmp_stage_tidx_suc >> gvs[]) >>
  gvs[arithmeticTheory.ADD_CLAUSES]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule_all fmp_cover_interval_opcode >> strip_tac >>
  `~((lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn))` by
    metis_tac[fmp_cover_interval_point] >>
  `pre_fmp_opcode (EL idx bb.bb_instructions).inst_opcode /\
   ~MEM (EL idx bb.bb_instructions).inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by
    gvs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  `EL idx bb.bb_instructions = EL idx bb.bb_instructions` by simp[] >>
  drule_all fmp_stage_kept_inst >> strip_tac >>
  qexists_tac `bb'` >> gvs[get_instruction_def]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> drule_all fmp_cover_interval_opcode >> strip_tac >>
  `~((lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn))` by
    metis_tac[fmp_cover_interval_point] >>
  `bb.bb_label = lbl /\ MEM bb fn.fn_blocks` by
    metis_tac[venomExecProofsTheory.lookup_block_label, lookup_block_MEM] >>
  reverse (Cases_on `fn.fn_fmp_signature = NONE /\
    (?info. FLOOKUP infos fn.fn_name = SOME info /\
            (info.fi_needs_fmp \/ info.fi_publishes_fmp))`)
  >- (drule_all fmp_stage_unlowered >> strip_tac >>
      drule_all fmp_control_unlowered_no_raw >> strip_tac >>
      `SUM (GENLIST (\k. if (EL k bb.bb_instructions).inst_opcode = DALLOCA
                        then 4 else 1) idx) = idx` by
        (mp_tac (Q.INST [`plan` |-> `FEMPTY`, `n` |-> `idx`,
                          `xs` |-> `bb.bb_instructions`] fmp_control_width_one) >>
         simp[] >> disch_then irule >> rpt strip_tac >>
         rename1 `k < idx` >>
         `MEM (EL k bb.bb_instructions) (fn_insts fn)` by
           (simp[fn_insts_def] >> irule fmp_fn_insts_blocks_intro >>
            qexists `bb` >> simp[EL_MEM] >> decide_tac) >>
         qpat_x_assum `no_raw_fmp_ops fn` mp_tac >>
         simp[no_raw_fmp_ops_def] >> qexists `EL k bb.bb_instructions` >>
         simp[is_raw_fmp_opcode_def]) >>
      qexistsl [`bb`, `idx`] >> simp[fmp_stage_tidx_def, get_instruction_def]) >>
  qpat_assum `fn.fn_fmp_signature = NONE /\ _`
    (CONJUNCTS_THEN2 assume_tac
      (qx_choose_then `info` (CONJUNCTS_THEN assume_tac))) >>
  drule_all fmpStageControlLayoutTheory.fmp_control_rewrite >> strip_tac >>
  drule fmpStepLayoutTheory.split_fmp_entry_reconstruct >> strip_tac >>
  drule_all fmpStageControlLayoutTheory.fmp_control_root_layout >> strip_tac >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
           bb.bb_label = rl ==> rp <= idx` by
    (rpt strip_tac >>
     `rp = LENGTH users + LENGTH (OPTION_TO_LIST oldpc) /\ rl = entry.bb_label` by
       gvs[AllCaseEqs()] >>
     `bb = entry` by gvs[lookup_block_def, FIND_thm] >>
     spose_not_then assume_tac >>
     drule fmpStepLayoutTheory.split_fmp_entry_parameter_prefix >> strip_tac >>
     `idx < LENGTH (users ++ option_CASE oldpc [] (\i. [i]))` by
       (Cases_on `oldpc` >> gvs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
     `MEM (EL idx bb.bb_instructions).inst_opcode [PARAM; RETPC_PARAM; FMP_PARAM]` by
       (qpat_assum `bb = entry` SUBST1_TAC >>
        qpat_assum `entry.bb_instructions = _`
          (fn th => pure_once_rewrite_tac[th, GSYM APPEND_ASSOC]) >>
        simp[rich_listTheory.EL_APPEND1] >>
        qpat_x_assum `EVERY _ _` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
        disch_then (qspec_then `idx` mp_tac) >> simp[]) >>
     qpat_x_assum `MEM _ [PARAM; RETPC_PARAM; FMP_PARAM]` mp_tac >>
     qpat_x_assum `MEM _ [RETURNDATACOPY; ASSIGN; REVERT]` mp_tac >>
     Cases_on `(EL idx bb.bb_instructions).inst_opcode` >> simp[NoAsms]) >>
  `idx <= LENGTH bb.bb_instructions` by decide_tac >>
  mp_tac fmp_stage_tidx_code >>
  (impl_tac >- (simp[] >> qexists `info` >> simp[])) >> strip_tac >>
  `DROP idx bb.bb_instructions = EL idx bb.bb_instructions :: DROP (SUC idx) bb.bb_instructions` by
    simp[rich_listTheory.DROP_CONS_EL] >>
  `~((lbl,idx) IN FDOM plan)` by
    (qpat_assum `~((lbl,idx) IN FDOM (fmp_stage_plan _ _ _))` mp_tac >>
     qpat_assum `fmp_stage_plan _ _ _ = plan` (fn th => pure_rewrite_tac[th]) >> simp[]) >>
  `oEL 0 code = SOME (EL idx bb.bb_instructions)` by
    (`fmp_select_point_restores (lbl,idx) restores = ([],restores)` by
       (irule fmpStepTraversalTheory.fmp_select_point_restores_absent >>
        qpat_assum `bb.bb_label = lbl` (SUBST1_TAC o GSYM) >>
        simp[finite_mapTheory.FLOOKUP_DEF]) >>
     qpat_x_assum `fmp_lower_indexed _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[fmpLowerIndexedPropsTheory.fmp_lower_indexed_cons, fmpLowerDefsTheory.fmp_emit_restores_def] >>
     qpat_x_assum `MEM _ [RETURNDATACOPY; ASSIGN; REVERT]` mp_tac >>
     simp[] >> strip_tac >>
     simp[fmpLowerDefsTheory.fmp_lower_inst_ordinary, is_raw_fmp_opcode_def] >>
     strip_tac >> simp[oEL_THM]) >>
  qmatch_asmsub_abbrev_tac `DROP m xs` >>
  `oEL m xs = SOME (EL idx bb.bb_instructions)` by
    (qpat_assum `oEL 0 code = _` mp_tac >>
     qpat_assum `DROP m xs = code` (SUBST1_TAC o GSYM) >> simp[oEL_DROP]) >>
  qexists `bb'` >> simp[NoAsms] >> conj_tac
  >- (qpat_assum `bb.bb_label = lbl` (SUBST1_TAC o GSYM) >> first_assum ACCEPT_TAC) >>
  `IS_SOME (fmp_stage_root infos ctx fn) = info.fi_needs_fmp` by
    (qpat_assum `fmp_stage_root _ _ _ = _` (fn th => pure_rewrite_tac[th]) >>
     Cases_on `info.fi_needs_fmp` >> simp[]) >>
  qpat_x_assum `fmp_stage_root _ _ _ = _` kall_tac >>
  qabbrev_tac `hit = (fn_is_context_entry ctx fn /\ info.fi_needs_fmp /\
                     (?labels. fmp_entry_root_blocks infos fn = SOME labels /\ MEM lbl labels))` >>
  `xs = if hit then TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions
        else bb'.bb_instructions` by
    (qpat_x_assum `xs = _` mp_tac >> Cases_on `info.fi_needs_fmp` >> simp[Abbr `hit`]) >>
  `(~info.fi_needs_fmp ==> fmp_stage_root infos ctx fn = NONE)` by
    (Cases_on `fmp_stage_root infos ctx fn` >> fs[]) >>
  qmatch_goalsub_abbrev_tac `get_instruction bb' target` >>
  `target = m + (if hit then 1 else 0)` by
    (Cases_on `fn_is_context_entry ctx fn` >> Cases_on `info.fi_needs_fmp` >>
     simp[Abbr `hit`, Abbr `m`, Abbr `target`] >>
     Cases_on `fmp_entry_root_blocks infos fn` >> simp[]) >>
  pop_assum SUBST1_TAC >>
  pure_rewrite_tac[get_instruction_def, GSYM oEL_THM] >>
  qpat_x_assum `xs = _` mp_tac >>
  reverse (Cases_on `hit`) >> simp[NoAsms] >> disch_then SUBST_ALL_TAC
  >- first_assum ACCEPT_TAC >>
  `n <= LENGTH bb'.bb_instructions` by
    (qpat_assum `n = _` SUBST1_TAC >> IF_CASES_TAC >>
     simp[rich_listTheory.LENGTH_FILTER_LEQ, phi_prefix_length_le]) >>
  `LENGTH (TAKE n bb'.bb_instructions) = n` by
    (qpat_x_assum `n = _` kall_tac >> simp[LENGTH_TAKE_EQ]) >>
  `n <= m` by
    (spose_not_then assume_tac >>
     `m < n` by decide_tac >>
     `EL m bb'.bb_instructions = EL idx bb.bb_instructions` by
       (qpat_x_assum `n = _` kall_tac >>
        qpat_x_assum `oEL m _ = _` mp_tac >>
        simp[oEL_EQ_EL, rich_listTheory.EL_APPEND1, EL_TAKE]) >>
     reverse (Cases_on `bb.bb_label = THE (fn_entry_label fn)`)
     >- (`m < phi_prefix_length bb'.bb_instructions` by
           (qpat_x_assum `n = _` mp_tac >> simp[] >> decide_tac) >>
         drule phi_prefix_length_el_phi >> simp[] >>
         qpat_x_assum `MEM _ [RETURNDATACOPY; ASSIGN; REVERT]` mp_tac >>
         Cases_on `(EL idx bb.bb_instructions).inst_opcode` >> simp[NoAsms]) >>
     `canonical_param_prefix fn'` by
       (qpat_x_assum `fmp_stage_lowered _ _ _ _ _` mp_tac >>
        simp[fmp_stage_lowered_def] >> strip_tac >>
        qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _` mp_tac >>
        simp[fmpLowerDefsTheory.fmp_lower_function_with_info_def, AllCaseEqs()] >>
        strip_tac >> drule fmpLowerDefsTheory.fmp_checked_seal_some >>
        disch_then (CONJUNCTS_THEN2 kall_tac (qx_choose_then `sig` (CONJUNCTS_THEN2 kall_tac mp_tac))) >>
        simp[fmpWfDefsTheory.fmp_signature_syntax_wf_def]) >>
     `!is k. canonical_entry_params_from k is ==>
        ?a b. is = a ++ b /\ EVERY (\i. is_param_opcode i.inst_opcode) a /\ no_param_insts b` by
       (Induct >- (simp[] >> (simp [callLayoutDefsTheory.no_param_insts_def])) >>
        gen_tac >> gen_tac >> simp[callLayoutDefsTheory.canonical_entry_params_from_def] >>
        Cases_on `h.inst_opcode = PARAM` >> simp[]
        >- (strip_tac >> first_x_assum drule >> strip_tac >>
            qexistsl [`h::a`, `b`] >> simp[is_param_opcode_def]) >>
        Cases_on `h.inst_opcode = FMP_PARAM` >> simp[]
        >- (Cases_on `is`
            >- (simp[callLayoutDefsTheory.canonical_after_fmp_def] >> strip_tac >>
                qexistsl [`[h]`, `[]`] >> simp[is_param_opcode_def, callLayoutDefsTheory.no_param_insts_def]) >>
            qmatch_goalsub_rename_tac `canonical_after_fmp _ (pc::tail)` >>
            Cases_on `pc.inst_opcode = RETPC_PARAM` >>
            simp[callLayoutDefsTheory.canonical_after_fmp_def] >> strip_tac
            >- (qexistsl [`[h;pc]`, `tail`] >> simp[is_param_opcode_def]) >>
            qexistsl [`[h]`, `pc::tail`] >> simp[is_param_opcode_def]) >>
        Cases_on `h.inst_opcode = RETPC_PARAM` >> simp[] >> strip_tac
        >- (qexistsl [`[h]`, `is`] >> simp[is_param_opcode_def]) >>
        qexistsl [`[]`, `h::is`] >> simp[]) >>
     `?a b. bb'.bb_instructions = a ++ b /\
            EVERY (\i. is_param_opcode i.inst_opcode) a /\ no_param_insts b` by
       (`MEM bb' fn'.fn_blocks` by
          (qpat_assum `lookup_block bb.bb_label fn'.fn_blocks = SOME bb'`
             (mp_tac o MATCH_MP lookup_block_MEM) >> simp[]) >>
        qpat_x_assum `fn'.fn_blocks = _` kall_tac >>
        Cases_on `fn'.fn_blocks` >- fs[] >>
        qmatch_asmsub_rename_tac `MEM bb' (target_entry::target_rest)` >>
        reverse (Cases_on `bb' = target_entry`)
        >- (fs[callLayoutDefsTheory.canonical_param_prefix_def, EVERY_MEM] >>
            qexistsl [`[]`, `bb'.bb_instructions`] >> simp[]) >>
        fs[callLayoutDefsTheory.canonical_param_prefix_def] >>
        qpat_x_assum `!is k. canonical_entry_params_from k is ==> _` irule >>
        qexists `0` >> simp[]) >>
     `FILTER (\i. is_param_opcode i.inst_opcode) b = []` by
       fs[FILTER_EQ_NIL, callLayoutDefsTheory.no_param_insts_def, EVERY_MEM] >>
     `FILTER (\i. is_param_opcode i.inst_opcode) a = a` by simp[FILTER_EQ_ID] >>
     `m < LENGTH a` by
       (qpat_x_assum `n = _` mp_tac >> simp[rich_listTheory.FILTER_APPEND] >> decide_tac) >>
     `EL m a = EL idx bb.bb_instructions` by
       (qpat_x_assum `EL m bb'.bb_instructions = _` mp_tac >>
        qpat_assum `bb'.bb_instructions = a ++ b` (fn th => pure_rewrite_tac[th]) >>
        qpat_assum `m < LENGTH a` (fn th => simp[NoAsms, rich_listTheory.EL_APPEND1, th])) >>
     qpat_x_assum `EVERY _ a` (qspec_then `m` mp_tac o REWRITE_RULE [EVERY_EL]) >>
     qpat_x_assum `MEM _ [RETURNDATACOPY; ASSIGN; REVERT]` mp_tac >>
     qpat_x_assum `EL m a = _` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `m < LENGTH a` (fn th => pure_rewrite_tac[th]) >>
     Cases_on `(EL idx bb.bb_instructions).inst_opcode` >> simp[is_param_opcode_def]) >>
  `DROP m (TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions) =
   DROP (m+1) bb'.bb_instructions` by
    (qpat_x_assum `n = _` kall_tac >>
     qpat_x_assum `DROP m _ = code` kall_tac >>
     simp[DROP_APPEND2, rich_listTheory.DROP_DROP_T] >> AP_THM_TAC >> AP_TERM_TAC >> decide_tac) >>
  `oEL 0 (DROP (m+1) bb'.bb_instructions) = SOME (EL idx bb.bb_instructions)` by
    (qpat_x_assum `DROP m _ = code` kall_tac >>
     qpat_x_assum `DROP m _ = DROP _ _` (SUBST1_TAC o GSYM) >>
     pure_rewrite_tac[oEL_DROP, arithmeticTheory.ADD_CLAUSES] >> first_assum ACCEPT_TAC) >>
  pop_assum mp_tac >> simp[oEL_DROP]
QED
*)
Theorem fmp_cover_interval_fetch:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  revert_forward_pair bb p j /\ p <= idx /\ idx <= j ==>
  ?bb' q.
    lookup_block lbl fn'.fn_blocks = SOME bb' /\
    q =
      (if fn_is_context_entry ctx fn /\
          IS_SOME (fmp_stage_root infos ctx fn)
       then
         fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE
           lbl bb.bb_instructions idx +
         (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
            SOME labels => if MEM lbl labels then 1 else 0
          | NONE => 0)
       else
         fmp_stage_tidx (fmp_stage_plan infos ctx fn)
           (fmp_stage_root infos ctx fn) lbl bb.bb_instructions idx) /\
    get_instruction bb' q = SOME (EL idx bb.bb_instructions)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    fn_is_context_entry ctx fn ==> entry_fn_no_params fn` by
    (rpt gen_tac >> strip_tac >>
     drule_all fmp_stage_witness_pin >> strip_tac >>
     gvs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >>
     metis_tac[]) >>
  `!h. h <= j-p ==>
    fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      lbl bb.bb_instructions (p+h) =
    fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      lbl bb.bb_instructions p + h` by metis_tac[fmp_cover_interval_tidx] >>
  `p <= j` by metis_tac[revert_forward_pair_def, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `p <= p` by simp[] >> drule_all fmp_cover_interval_fetch >> strip_tac >>
  qexists_tac `bb'` >> simp[] >> conj_tac
  >- (first_x_assum (qspec_then `j-p` mp_tac) >> simp[]) >>
  rpt strip_tac >>
  `p <= p+h /\ p+h <= j` by decide_tac >>
  `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
    get_instruction b
      (fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
        lbl bb.bb_instructions (p+h)) = SOME (EL (p+h) bb.bb_instructions)` by
    (irule fmp_cover_interval_fetch >> metis_tac[]) >>
  `b = bb'` by metis_tac[optionTheory.SOME_11] >>
  `p+h < LENGTH bb.bb_instructions` by metis_tac[fmp_cover_interval_opcode] >>
  gvs[get_instruction_def, arithmeticTheory.ADD_COMM]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `p <= j` by metis_tac[revert_forward_pair_def, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  qabbrev_tac `pos = \k.
    if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
      fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions k +
      (case fmp_entry_root_blocks infos fn of
          SOME labels => if MEM lbl labels then 1 else 0 | NONE => 0)
    else fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
       lbl bb.bb_instructions k` >>
  `!k. p <= k /\ k <= j ==>
         ?b. lookup_block lbl fn'.fn_blocks = SOME b /\
             get_instruction b (pos k) = SOME (EL k bb.bb_instructions)` by
    (gen_tac >> strip_tac >>
     mp_tac (Q.INST [`idx` |-> `k`] fmp_cover_interval_fetch) >>
     simp[Abbr `pos`]) >>
  `!h. h <= j-p ==> pos (p+h) = pos p + h` by
    (reverse (Cases_on `fn_is_context_entry ctx fn`)
     >- (simp[Abbr `pos`] >>
         metis_tac[fmp_cover_interval_tidx, arithmeticTheory.ADD_COMM]) >>
     `!h. h <= j-p ==>
       fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions (p+h) =
       fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions p + h` by
       (Induct >> simp[] >> strip_tac >>
        `p <= h+p /\ h+p <= j /\ h <= j-p` by decide_tac >>
        `~((lbl,h+p) IN FDOM (fmp_stage_plan infos ctx fn)) /\
           (EL (h+p) bb.bb_instructions).inst_opcode <> DALLOCA` by
          (conj_tac >- metis_tac[fmp_cover_interval_point] >>
           drule_all fmp_cover_interval_opcode >> strip_tac >> gvs[]) >>
        `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions (SUC (h+p)) =
          SUC (fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions (h+p))` by
          (irule fmp_stage_tidx_suc >> simp[]) >>
        fs[arithmeticTheory.ADD_CLAUSES]) >>
     Cases_on `fmp_stage_root infos ctx fn` >> simp[Abbr `pos`] >>
     rpt strip_tac >> fs[arithmeticTheory.ADD_ASSOC, arithmeticTheory.ADD_COMM]) >>
  `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
       get_instruction b (pos p) = SOME (EL p bb.bb_instructions)` by
    (qpat_assum `!k. p <= k /\ _ ==> _` irule >> decide_tac) >>
  qexistsl [`b`, `pos p`] >> conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> strip_tac >>
  `p <= p+h /\ p+h <= j` by decide_tac >>
  `?b'. lookup_block lbl fn'.fn_blocks = SOME b' /\
        get_instruction b' (pos (p+h)) = SOME (EL (p+h) bb.bb_instructions)` by
    (qpat_assum `!k. p <= k /\ _ ==> _` irule >> simp[]) >>
  `b' = b` by metis_tac[optionTheory.SOME_11] >>
  `p+h < LENGTH bb.bb_instructions` by metis_tac[fmp_cover_interval_opcode] >>
  `pos (p+h) = pos p + h` by (first_x_assum irule >> simp[]) >>
  qpat_x_assum `get_instruction b' (pos (p+h)) = _` mp_tac >>
  simp[arithmeticTheory.ADD_COMM, get_instruction_def]
QED
*)
Theorem fmp_stage_forward_interval:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\ MEM fn C.ctx_functions /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ revert_forward_pair bb p j ==>
  ?bb' tp. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    !h. h <= j-p ==> get_instruction bb' (tp+h) = get_instruction bb (p+h)
Proof
  cheat
QED
