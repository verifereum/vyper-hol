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

(* The raw entry split survives checked restore erasure, so successful
   lowering has a root exactly when the function needs one. *)
Theorem fmp_cover_root_present[local]:
  fmp_stage_lowered infos ctx runner fn fn' ==>
  (IS_SOME (fmp_stage_root infos ctx fn) <=>
   fn.fn_fmp_signature = NONE /\
   ?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp)
Proof
  disch_tac >> iff_tac
  >- (Cases_on `FLOOKUP infos fn.fn_name` >>
      simp[optionTheory.IS_SOME_EXISTS, fmp_stage_root_def, AllCaseEqs()] >>
      rpt strip_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  drule fmpStageControlLayoutTheory.fmp_control_rewrite >> simp[] >> strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by
    gvs[fmpReclaimDefsTheory.analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by
    fs[fmp_stage_lowered_def] >>
  drule_all fmpRestoreEraseEntryTheory.fmp_checked_split_raw_entry >>
  strip_tac >> simp[fmp_stage_root_def]
QED

Theorem fmp_cover_erased_cut[local]:
  n <= idx /\ n <= LENGTH xs /\
  EVERY (\i. i.inst_opcode <> SETFMP) (TAKE n xs) ==>
  n <= fmp_erased_index xs idx
Proof
  strip_tac >>
  `LENGTH (TAKE n xs) = n` by simp[LENGTH_TAKE_EQ] >>
  drule fmpRestoreErasePlanTheory.fmp_erased_index_kept_prefix >>
  disch_then (qspecl_then [`DROP n xs`, `idx`] mp_tac) >> simp[]
QED

(* A forwarding instruction is past the source cut, even after erasure:
   neither its parameter prefix nor its PHI prefix contains a SETFMP. *)
Theorem fmp_cover_forward_cut[local]:
  IS_SOME (fmp_stage_root infos ctx fn) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  ~is_param_opcode (EL idx bb.bb_instructions).inst_opcode /\
  (EL idx bb.bb_instructions).inst_opcode <> PHI ==>
  (if fn_entry_label fn = SOME lbl then
     LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
   else phi_prefix_length bb.bb_instructions) <= fmp_erased_index bb.bb_instructions idx
Proof
  strip_tac >> Cases_on `fn_entry_label fn = SOME lbl` >> simp[]
  >- (`?users pc tail. split_fmp_entry fn = SOME (FmpEntryLayout users pc tail)` by
        (qpat_x_assum `IS_SOME _` mp_tac >>
         simp[optionTheory.IS_SOME_EXISTS, fmp_stage_root_def, AllCaseEqs()] >>
         rpt strip_tac >> metis_tac[]) >>
      drule_all fmp_control_entry_prefix >> strip_tac >>
      `LENGTH prefix <= idx` by
        (spose_not_then assume_tac >> `idx < LENGTH prefix` by decide_tac >>
         qpat_assum `EVERY _ prefix` (qspec_then `idx` mp_tac o REWRITE_RULE [EVERY_EL]) >>
         fs[rich_listTheory.EL_APPEND1]) >>
      `EVERY (\i. i.inst_opcode <> SETFMP) prefix` by
        (fs[EVERY_MEM, is_param_opcode_iff] >> rpt strip_tac >>
         first_x_assum drule >> simp[]) >>
      qpat_x_assum `LENGTH prefix = _` kall_tac >>
      simp[] >> irule fmp_cover_erased_cut >> simp[TAKE_APPEND1]) >>
  irule fmp_cover_erased_cut >> simp[phi_prefix_length_le] >>
  conj_tac
  >- (spose_not_then assume_tac >>
      `idx < phi_prefix_length bb.bb_instructions` by decide_tac >>
      drule phi_prefix_length_el_phi >> simp[]) >>
  simp[EVERY_EL, LENGTH_TAKE_EQ, phi_prefix_length_le] >>
  gen_tac >> disch_tac >> simp[EL_TAKE, phi_prefix_length_el_phi]
QED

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
  strip_tac >> drule_all fmp_cover_interval_opcode >> strip_tac >>
  `~((lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn))` by
    metis_tac[fmp_cover_interval_point] >>
  `pre_fmp_opcode (EL idx bb.bb_instructions).inst_opcode /\
   ~MEM (EL idx bb.bb_instructions).inst_opcode [DALLOCA; INVOKE; RETPC_PARAM] /\
   ~is_param_opcode (EL idx bb.bb_instructions).inst_opcode /\
   (EL idx bb.bb_instructions).inst_opcode <> PHI` by
    fs[fmpRestoreCheckTheory.pre_fmp_opcode_def, is_param_opcode_iff] >>
  mp_tac (Q.INST [`inst` |-> `EL idx bb.bb_instructions`] fmp_stage_kept_inst) >>
  (impl_tac >- simp[]) >> strip_tac >>
  `get_instruction bb' (i + shift) = SOME (EL idx bb.bb_instructions)` by
    simp[get_instruction_def, IgnAsm `i = _`, IgnAsm `shift = _`] >>
  drule fmp_cover_root_present >> disch_tac >>
  `IS_SOME (fmp_stage_root infos ctx fn) ==>
   (if fn_entry_label fn = SOME lbl then
      LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) bb.bb_instructions)
    else phi_prefix_length bb.bb_instructions) <= i` by
    (strip_tac >> drule_all fmp_cover_forward_cut >> disch_tac >>
     qpat_assum `i = _` SUBST1_TAC >> simp[] >>
     irule arithmeticTheory.LESS_EQ_TRANS >>
     goal_assum (drule_at Any) >>
     simp[fmpRestoreEraseTheory.fmp_erased_index_def, fmp_control_tidx_lower]) >>
  qexistsl [`bb'`, `i + shift`] >>
  simp[IgnAsm `i = _`, IgnAsm `shift = _`, IgnAsm `IS_SOME _ <=> _`] >>
  qpat_x_assum `MEM _ [RETURNDATACOPY; ASSIGN; REVERT]` kall_tac >>
  reverse (Cases_on `fn_is_context_entry ctx fn`) >- gvs[] >>
  Cases_on `fmp_stage_root infos ctx fn` >>
  Cases_on `FLOOKUP infos fn.fn_name` >> gvs[] >>
  Cases_on `fn.fn_fmp_signature = NONE` >> gvs[] >>
  Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)` >> gvs[]
QED

Theorem fmp_stage_forward_interval:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\ MEM fn C.ctx_functions /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ revert_forward_pair bb p j ==>
  ?bb' tp. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    !h. h <= j-p ==> get_instruction bb' (tp+h) = get_instruction bb (p+h)
Proof
  strip_tac >>
  `p <= j` by metis_tac[revert_forward_pair_def, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  qabbrev_tac `pos = \k.
    if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
      fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions k +
      (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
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
           (EL (h+p) bb.bb_instructions).inst_opcode <> DALLOCA /\
           (EL (h+p) bb.bb_instructions).inst_opcode <> SETFMP` by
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
