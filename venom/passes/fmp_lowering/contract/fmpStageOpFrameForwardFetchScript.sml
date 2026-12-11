Theory fmpStageOpFrameForwardFetch
Ancestors
  venomPassDispatcher
  fmpStageCoverForwardInterval
  fmpStageControl fmpStageOpBase fmpStageRel fmpStepReclaim
  lowerDloadPtrForward o1PassContract contextCodegenRel venomExecSemantics
  venomExecProofs venomInst venomWf list

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> `p <= j` by metis_tac[revert_forward_pair_def, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `p <= p` by simp[] >> drule_all fmp_cover_interval_fetch >> strip_tac >>
  qexists_tac `bb'` >> simp[] >> rpt strip_tac >>
  `p <= p+h /\ p+h <= j` by decide_tac >>
  `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
    get_instruction b
      (fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
        lbl bb.bb_instructions (p+h)) = SOME (EL (p+h) bb.bb_instructions)` by
    (irule fmp_cover_interval_fetch >> metis_tac[]) >>
  `b = bb'` by metis_tac[optionTheory.SOME_11] >>
  drule_all fmp_cover_interval_tidx >> disch_tac >>
  `p+h < LENGTH bb.bb_instructions` by metis_tac[fmp_cover_interval_opcode] >>
  gvs[get_instruction_def, arithmeticTheory.ADD_COMM]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `p <= j` by metis_tac[revert_forward_pair_def, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  qabbrev_tac `pos = \k.
    if fn_is_context_entry ctx fn then
      fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions k +
      (if fmp_stage_root infos ctx fn <> NONE /\
          (?labels. fmp_entry_root_blocks infos fn = SOME labels /\ MEM lbl labels)
       then 1 else 0)
    else fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
       lbl bb.bb_instructions k` >>
  `!k. p <= k /\ k <= j ==>
         ?b. lookup_block lbl fn'.fn_blocks = SOME b /\
             get_instruction b (pos k) = SOME (EL k bb.bb_instructions)` by
    (gen_tac >> strip_tac >>
     mp_tac (Q.INST [`idx` |-> `k`] fmp_cover_interval_fetch) >>
     simp[Abbr `pos`] >>
     Cases_on `fn_is_context_entry ctx fn` >> simp[] >>
     Cases_on `fmp_stage_root infos ctx fn` >> simp[] >>
     Cases_on `fmp_entry_root_blocks infos fn` >> simp[]) >>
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
     simp[Abbr `pos`] >> rpt strip_tac >> fs[arithmeticTheory.ADD_ASSOC, arithmeticTheory.ADD_COMM]) >>
  `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
       get_instruction b (pos p) = SOME (EL p bb.bb_instructions)` by
    (qpat_assum `!k. p <= k /\ _ ==> _` irule >> decide_tac) >>
  qexistsl [`b`, `pos p`] >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[Abbr `pos`] >>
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
Theorem fmp_forward_fetch_static[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ revert_forward_pair bb p j ==>
  ?bb' tp. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    tp =
      (if fn_is_context_entry ctx fn then
         fmp_stage_tidx (fmp_stage_plan infos ctx fn)
           NONE lbl bb.bb_instructions p +
         (if fmp_stage_root infos ctx fn <> NONE /\
             (?labels. fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
                       MEM lbl labels)
          then 1 else 0)
       else
         fmp_stage_tidx (fmp_stage_plan infos ctx fn)
           (fmp_stage_root infos ctx fn) lbl bb.bb_instructions p) /\
    (!h. h <= j-p ==>
      get_instruction bb (p+h) = get_instruction bb' (tp+h))
Proof
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[Once fmp_stage_rel_def] >> strip_tac >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_frame_rel_def] >> strip_tac >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    fn_is_context_entry ctx fn ==> entry_fn_no_params fn` by
    (rpt gen_tac >> strip_tac >>
     drule_all fmp_stage_witness_pin >> strip_tac >>
     gvs[o1_fn_shape_def]) >>
  drule_all fmp_forward_fetch_static >> strip_tac >>
  qexists_tac `bb'` >> gvs[arithmeticTheory.ADD_COMM]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[Once fmp_stage_rel_def] >> strip_tac >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_frame_rel_def] >> strip_tac >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    fn_is_context_entry ctx fn ==> entry_fn_no_params fn` by
    (rpt strip_tac >> drule_all fmp_stage_witness_pin >> strip_tac >> gvs[o1_fn_shape_def]) >>
  drule_all fmp_forward_fetch_static >> strip_tac >>
  `t.vs_inst_idx = tp` by
    (qabbrev_tac `lbl = s.vs_current_bb` >> qabbrev_tac `p = s.vs_inst_idx` >>
     qpat_x_assum `lbl = t.vs_current_bb` kall_tac >>
     reverse (Cases_on `fn_is_context_entry ctx fn`)
     >- (Cases_on `fmp_stage_root infos ctx fn` >-
           fs[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
         qmatch_asmsub_rename_tac `fmp_stage_root infos ctx fn = SOME root` >>
         Cases_on `root` >>
         fs[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
         IF_CASES_TAC >> fs[fmp_stage_tidx_def]) >>
     `fmp_stage_root infos ctx fn <> NONE <=>
        fn.fn_fmp_signature = NONE /\
        (?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp) /\
        IS_SOME (split_fmp_entry fn)` by
       (Cases_on `fn.fn_blocks` >- fs[lookup_block_def, FIND_thm] >>
        Cases_on `FLOOKUP infos fn.fn_name` >> Cases_on `split_fmp_entry fn` >>
        simp[fmp_stage_root_def, AllCaseEqs()]) >>
     `fmp_stage_root_at infos ctx fn lbl =
        if fmp_stage_root infos ctx fn <> NONE /\
           (?labels. fmp_entry_root_blocks infos fn = SOME labels /\ MEM lbl labels)
        then SOME (lbl, if fn_entry_label fn = SOME lbl then
           LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
           else phi_prefix_length bb.bb_instructions) else NONE` by
       (mp_tac fmp_control_source_root >> simp[] >>
        Cases_on `FLOOKUP infos fn.fn_name` >> simp[] >>
        qmatch_asmsub_rename_tac `FLOOKUP infos fn.fn_name = SOME info` >>
        Cases_on `info.fi_needs_fmp` >> Cases_on `IS_SOME (split_fmp_entry fn)` >> simp[]) >>
     qpat_x_assum `fmp_stage_root _ _ _ <> NONE <=> _` kall_tac >>
     qabbrev_tac `hit = (fmp_stage_root infos ctx fn <> NONE /\
           (?labels. fmp_entry_root_blocks infos fn = SOME labels /\ MEM lbl labels))` >>
     reverse (Cases_on `hit`) >- fs[] >>
     `fmp_stage_root infos ctx fn <> NONE` by fs[markerTheory.Abbrev_def] >>
     (* At a selected root, the copy is already at or past the insertion cut. *)
     `entry_fn_no_params fn` by
       (Cases_on `fmp_stage_root infos ctx fn` >> gvs[] >>
        qmatch_asmsub_rename_tac `fmp_stage_root infos ctx fn = SOME root` >>
        Cases_on `root` >> metis_tac[]) >>
     `FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions = []` by
       (`MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
        fs[entry_fn_no_params_def, fn_insts_def, fn_insts_blocks_MEM,
           FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
     `phi_prefix_length bb.bb_instructions <= p` by
       (spose_not_then assume_tac >>
        `p < phi_prefix_length bb.bb_instructions` by decide_tac >>
        `p <= j` by metis_tac[revert_forward_pair_def, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
        `p <= p` by simp[] >> drule_all fmp_cover_interval_opcode >> strip_tac >>
        drule phi_prefix_length_el_phi >> gvs[]) >>
     Cases_on `fn_entry_label fn = SOME lbl` >> fs[fmp_stage_tidx_def]) >>
  qexists `bb'` >> metis_tac[arithmeticTheory.ADD_COMM]
QED
*)
Theorem fmp_forward_fetch:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = RETURNDATACOPY /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx j ==>
  ?fn' bb'. lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    (!h. h <= j-s.vs_inst_idx ==>
      get_instruction bb (s.vs_inst_idx+h) =
      get_instruction bb' (t.vs_inst_idx+h))
Proof
  cheat
QED
