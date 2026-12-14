(*
 * The control side of FmpLowering's stage simulation: where a source
 * instruction sits in the lowered block, how the control map moves over
 * one instruction.
 *
 * TOP-LEVEL:
 *   fmp_stage_tidx_code    - the lowered code from a source index on
 *   fmp_stage_unlowered    - an unrewritten function keeps its blocks
 *   fmp_stage_tidx_suc     - the control map over one kept instruction
 *   fmp_stage_plan_point   - a planned restore sits at a reclaim point
 *   fmp_stage_kept_inst    - a kept instruction's place in the target
 *   fmp_stage_root_crossing - the source step reaching the root
 *)
Theory fmpStageControl
Ancestors
  fmpStageRel o1PassContract fmpRestoreCheck venomPassDispatcher fmpLowerDefs fmpReclaimDefs fmpWfDefs venomInst
  finite_map list rich_list fmpStepLayout fmpLowerProps
  fmpStageControlWalk fmpStageControlLayout fmpRestoreErasePlan fmpRestoreEraseShape
  fmpRestoreErase fmpRestoreEraseEntry callLayoutDefs fmpStepReclaim
  fmpStageControlErasedWalk fmpStageControlIncomingSuffix fmpStageControlSeedView
  fmpEntryRootPhase fmpStageControlSeedPhi fmpStepStructural venomExecSemantics
  fmpRestoreEraseProps

(* The checked parameter prefix survives restore erasure. *)
Theorem fmp_control_erased_entry_cut[local]:
  split_fmp_entry fn = SOME (FmpEntryLayout users oldpc tail) /\
  insts = users ++ OPTION_TO_LIST oldpc ++ tail /\
  LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= idx ==>
  LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= fmp_erased_index insts idx
Proof
  strip_tac >>
  `OPTION_TO_LIST oldpc = option_CASE oldpc [] (\i. [i])` by
    (Cases_on `oldpc` >> simp[OPTION_TO_LIST_def]) >>
  `EVERY (\i. i.inst_opcode <> SETFMP) (users ++ OPTION_TO_LIST oldpc)` by
    (asm_rewrite_tac[EVERY_MEM] >>
     drule (REWRITE_RULE [EVERY_MEM] split_fmp_entry_parameter_prefix) >>
     disch_then (fn th => rpt strip_tac >> drule th >> strip_tac >> gvs[])) >>
  qpat_x_assum `OPTION_TO_LIST oldpc = _` kall_tac >>
  `LENGTH (users ++ OPTION_TO_LIST oldpc) <= idx` by simp[] >>
  drule_all fmp_erased_index_kept_prefix >>
  disch_then (qspec_then `tail` mp_tac) >> simp[APPEND_ASSOC]
QED

(* The raw entry has the same checked parameter prefix as the stripped entry. *)
Theorem fmp_control_raw_entry_cut[local]:
  erase_dalloca_restores infos fn = strip_dalloca_restores fn /\
  wf_function (strip_dalloca_restores fn) /\
  split_fmp_entry (strip_dalloca_restores fn) = SOME (FmpEntryLayout users oldpc suffix) /\
  fn_entry_label fn = SOME lbl /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= idx ==>
  LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= fmp_erased_index bb.bb_instructions idx
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_checked_split_raw_entry >> strip_tac >>
  `bb = bb'` by gvs[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm] >>
  irule fmp_control_erased_entry_cut >> simp[] >> qexists_tac `fn` >> simp[]
QED

(* Select the installed block and undo just its context-entry seed. *)
Theorem fmp_control_seeded_view[local]:
  FLOOKUP infos fn.fn_name = SOME info /\
  fn_entry_label efn = fn_entry_label fn /\
  fn_is_context_entry ectx efn = fn_is_context_entry ctx fn /\
  (if fn_is_context_entry ectx efn /\ info.fi_needs_fmp then
     ?labels. fmp_entry_root_blocks infos efn = SOME labels /\
       fmp_make_entry_roots (cfg_analyze efn) efn.fn_bb_eom runner supply labels =
         SOME (roots,next)
   else roots = FEMPTY /\ next = supply) /\
  lookup_block lbl blocks = SOME pre ==>
  ?post. lookup_block lbl (fmp_install_entry_roots (THE (fn_entry_label efn)) roots blocks) =
           SOME post /\
    (if fn_is_context_entry ctx fn /\
        (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
           info.fi_needs_fmp /\ fmp_entry_root_blocks infos efn = SOME labels /\ MEM lbl labels)
     then TAKE (if lbl = THE (fn_entry_label fn) then
                  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) post.bb_instructions)
                else phi_prefix_length post.bb_instructions) post.bb_instructions ++
          DROP (SUC (if lbl = THE (fn_entry_label fn) then
                       LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) post.bb_instructions)
                     else phi_prefix_length post.bb_instructions)) post.bb_instructions
     else post.bb_instructions) = pre.bb_instructions
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `(!r. FLOOKUP roots lbl = SOME r ==> r.inst_opcode = INITIAL_FMP) /\
   (IS_SOME (FLOOKUP roots lbl) <=>
    fn_is_context_entry ctx fn /\
     (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
       info.fi_needs_fmp /\ fmp_entry_root_blocks infos efn = SOME labels /\ MEM lbl labels))` by
    (Cases_on `fn_is_context_entry ctx fn` >> Cases_on `info.fi_needs_fmp` >>
     gvs[FLOOKUP_EMPTY] >>
     conj_tac >- (rpt strip_tac >> drule_all fmp_make_entry_roots_bound >>
                  disch_then (qspec_then `0` strip_assume_tac) >> simp[]) >>
     drule fmp_entry_roots_domain >> simp[]) >>
  drule_all fmp_control_entry_seed_view >>
  disch_then (qspec_then `THE (fn_entry_label efn)` strip_assume_tac) >>
  qexists_tac `post` >> conj_tac >- (first_assum ACCEPT_TAC) >>
  qmatch_asmsub_abbrev_tac `IS_SOME (FLOOKUP roots lbl) <=> selected` >>
  qpat_x_assum `IS_SOME _ <=> selected` (SUBST1_TAC o SYM) >>
  qpat_x_assum `fn_entry_label efn = fn_entry_label fn` (SUBST1_TAC o SYM) >>
  qpat_x_assum `case FLOOKUP roots lbl of NONE => _ | SOME _ => _` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `FLOOKUP roots lbl` >>
  pure_rewrite_tac[LET_THM, optionTheory.option_case_def, optionTheory.IS_SOME_DEF,
                   COND_CLAUSES] >> BETA_TAC
  >- (disch_then SUBST1_TAC >> REFL_TAC) >>
  strip_tac >>
  qpat_assum `n = (if _ then LENGTH (FILTER _ post.bb_instructions) else _)`
    (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC
QED

(* Why: the step proofs read the target's code at the control map's index
   off the lowering's own walk; a point's restores come first, then its
   expansion. *)
Theorem fmp_stage_tidx_code:
  fmp_stage_lowered infos ctx runner fn fn' /\ MEM bb fn.fn_blocks /\
  fn.fn_fmp_signature = NONE /\
  (?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\
  idx <= LENGTH bb.bb_instructions /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
           bb.bb_label = rl ==> rp <= idx) ==>
  ?bb' ectx efn eidx plan restores sp code leftover sp'.
    lookup_block bb.bb_label fn'.fn_blocks = SOME bb' /\
    ectx = strip_ctx_dalloca_restores ctx /\
    efn = strip_dalloca_restores fn /\
    eidx = fmp_erased_index bb.bb_instructions idx /\
    analyze_fmp_reclaims infos ectx efn = SOME plan /\
    (!j b. MEM ((bb.bb_label,j),b) restores <=>
           eidx <= j /\ FLOOKUP plan (bb.bb_label,j) = SOME b) /\
    fmp_lower_indexed infos ectx runner bb.bb_label eidx sp restores
      (DROP eidx (FILTER (\i. i.inst_opcode <> SETFMP)
        bb.bb_instructions)) = SOME (code,leftover,sp') /\
    (?n xs.
       n = (if bb.bb_label = THE (fn_entry_label fn) then
              LENGTH (FILTER (\i. is_param_opcode i.inst_opcode)
                        bb'.bb_instructions)
            else phi_prefix_length bb'.bb_instructions) /\
       xs =
         (if fn_is_context_entry ctx fn /\
             (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
                info.fi_needs_fmp /\
                fmp_entry_root_blocks infos efn = SOME labels /\
                MEM bb.bb_label labels)
          then TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions
          else bb'.bb_instructions) /\
       DROP (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
               (if fn_is_context_entry ctx fn then NONE
                else fmp_stage_root infos ctx fn)
               bb.bb_label bb.bb_instructions idx) xs = code) /\
    MEM runner sp.irs_used_vars /\
    list_subset (fn_ir_vars fn) sp.irs_used_vars /\
    ALL_DISTINCT (MAP FST restores)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?info. _` (qx_choose_then `info` (map_every assume_tac o CONJUNCTS)) >>
  drule_all fmp_control_erased_walk_cut >> pure_rewrite_tac[LET_THM] >> BETA_TAC >>
  strip_tac >>
  qmatch_asmsub_rename_tac `fmp_lower_indexed _ _ _ _ 0 _ _ _ = SOME (walk_code,_,_)` >>
  qmatch_asmsub_abbrev_tac `DROP cut walk_code` >>
  qmatch_asmsub_abbrev_tac `DROP eidx (FILTER _ bb.bb_instructions)` >>
  `wf_function efn` by gvs[analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by fs[fmp_stage_lowered_def] >>
  `fn_is_context_entry ectx efn = fn_is_context_entry ctx fn /\
   fn_entry_label efn = fn_entry_label fn` by simp[] >>
  `efn.fn_fmp_signature = NONE /\ efn.fn_name = fn.fn_name` by
    simp[strip_dalloca_restores_def] >>
  `fmp_stage_root infos ectx efn = fmp_stage_root infos ctx fn` by
    (qpat_assum `efn = _` SUBST1_TAC >> qpat_assum `ectx = _` SUBST1_TAC >>
     irule fmp_stage_root_strip >>
     qpat_assum `efn = _` (fn th => once_rewrite_tac[GSYM th]) >> simp[]) >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  `FLOOKUP infos efn.fn_name = SOME info` by simp[] >>
  drule_all fmp_control_root_layout >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  drule fmp_lower_blocks_preserves_labels >> simp[] >> strip_tac >>
  `entry'.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> fs[OPTION_TO_LIST_def]) >>
  qabbrev_tac `rp = LENGTH users + LENGTH (OPTION_TO_LIST oldpc)` >>
  `fmp_stage_root infos ctx fn =
   (if info.fi_needs_fmp then SOME (entry'.bb_label,rp) else NONE)` by
    (fs[Abbr `rp`] >> metis_tac[]) >>
  sg `bb.bb_label = entry'.bb_label /\ IS_SOME root ==>
      LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= cut`
  >- (strip_tac >>
      `info.fi_needs_fmp` by (Cases_on `root` >> fs[]) >>
      `rp <= idx` by (qpat_assum `!rl rp. _` irule >> simp[]) >>
      `fn_entry_label fn = SOME bb.bb_label` by
        (qpat_assum `fn_entry_label efn = fn_entry_label fn` (SUBST1_TAC o SYM) >>
         pure_rewrite_tac[fn_entry_label_def, entry_block_def] >>
         qpat_assum `efn.fn_blocks = _` (fn th => pure_rewrite_tac[th]) >> simp[]) >>
      `LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= fmp_erased_index bb.bb_instructions idx` by
        (irule fmp_control_raw_entry_cut >>
         qpat_assum `efn = _` (fn th => once_rewrite_tac[GSYM th]) >>
         simp[GSYM markerTheory.Abbrev_def] >>
         qexistsl [`fn`, `infos`, `bb.bb_label`, `suffix`] >>
         qpat_assum `efn = _` (fn th => once_rewrite_tac[GSYM th]) >> simp[]) >>
      irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `eidx` >>
      simp[Abbr `rp`, Abbr `eidx`, IgnAsm `OPTION_TO_LIST oldpc = _`]) >>
  drule_all fmp_control_incoming_drop >> strip_tac >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (if fn_is_context_entry ctx fn then NONE else fmp_stage_root infos ctx fn)
       bb.bb_label bb.bb_instructions idx =
   cut + (if bb.bb_label = entry'.bb_label /\ IS_SOME root then 1 else 0)` by
    (qpat_assum `Abbrev (cut = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     Cases_on `fn_is_context_entry ctx fn` >> Cases_on `info.fi_needs_fmp` >>
     Cases_on `root` >> fs[fmp_stage_tidx_def] >> rw[] >> fs[]) >>
  drule_all fmp_control_seeded_view >> pure_rewrite_tac[LET_THM] >> BETA_TAC >>
  disch_then (qx_choose_then `seeded_bb` strip_assume_tac) >>
  qexistsl [`seeded_bb`, `plan`, `restores`, `sp`, `leftover`, `sp'`] >>
  qpat_assum `lookup_block _ (fmp_install_entry_roots _ _ _) = SOME seeded_bb` mp_tac >>
  qpat_assum `analyze_fmp_reclaims _ _ _ = SOME plan` mp_tac >>
  qpat_assum `fmp_lower_indexed _ _ _ _ eidx _ _ _ = _` mp_tac >>
  qpat_assum `DROP _ post.bb_instructions = _` mp_tac >>
  qpat_assum `(if _ then TAKE _ _ ++ DROP _ _ else _) = post.bb_instructions` mp_tac >>
  simp[] >> gvs[]
QED

(* Why: the other branches of the lowering keep the blocks (a sealed
   function, or one that neither takes nor publishes the FMP, whose plan
   must be empty); there the control map is the identity. *)
Theorem fmp_stage_unlowered:
  fmp_stage_lowered infos ctx runner fn fn' /\
  ~(fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
           (info.fi_needs_fmp \/ info.fi_publishes_fmp)) ==>
  fn'.fn_blocks = (strip_dalloca_restores fn).fn_blocks /\
  fmp_stage_plan infos ctx fn = FEMPTY /\ fmp_stage_root infos ctx fn = NONE
Proof
  simp[fmp_stage_lowered_def] >> strip_tac >>
  `(strip_dalloca_restores fn).fn_fmp_signature = fn.fn_fmp_signature` by
    simp[strip_dalloca_restores_def] >>
  Cases_on `fn.fn_fmp_signature`
  >- (gvs[fmp_lower_function_with_info_def, AllCaseEqs()] >>
      gvs[fmp_stage_plan_def, fmp_stage_root_def, fmp_checked_seal_def,
          fmp_seal_def, AllCaseEqs()] >>
      `FLAT (MAP (\bb. FLAT (MAP (\i. [] : (fmp_point # string) list)
                       bb.bb_instructions)) fn.fn_blocks) = []`
        by simp[FLAT_EQ_NIL, EVERY_MAP, combinTheory.o_DEF] >> simp[]) >>
  gvs[fmp_lower_function_with_info_def, AllCaseEqs(), fmp_stage_root_def] >>
  simp[fmp_stage_plan_def, analyze_fmp_reclaims_def]
QED

(* Why: past a point with no restore and a one-instruction expansion, the
   next point is one further on, unless the root comes in between. *)
Theorem fmp_stage_tidx_suc:
  ~((lbl,idx) IN FDOM plan) /\ (EL idx insts).inst_opcode <> DALLOCA /\
  (EL idx insts).inst_opcode <> SETFMP /\
  (!rl rp. root = SOME (rl,rp) /\ lbl = rl ==> rp <> SUC idx) ==>
  fmp_stage_tidx plan root lbl insts (SUC idx) =
    SUC (fmp_stage_tidx plan root lbl insts idx)
Proof
  strip_tac >> simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
  Cases_on `root` >> simp[] >> rename1 `SOME x` >> PairCases_on `x` >>
  simp[] >> rw[] >> fs[]
QED

Theorem restore_idle_tidx_mono:
  !j i. i <= j ==>
    fmp_stage_tidx plan root lbl insts i <= fmp_stage_tidx plan root lbl insts j
Proof
  Induct >> simp[] >> gen_tac >> strip_tac >>
  Cases_on `i = SUC j` >> simp[] >>
  `i <= j` by decide_tac >>
  first_x_assum drule >> strip_tac >>
  irule arithmeticTheory.LESS_EQ_TRANS >> goal_assum (drule_at Any) >>
  simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
  Cases_on `root` >> simp[] >>
  rename1 `SOME r` >> PairCases_on `r` >> simp[] >>
  rw[] >> fs[] >> decide_tac
QED

(* Why: a restore is planned only where fmp_reclaim_step pops, and it pops
   only at a reclaim point. *)
Theorem fmp_stage_plan_point:
  (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  idx < LENGTH bb.bb_instructions /\
  fmp_is_reclaim_point infos (EL idx bb.bb_instructions)
Proof
  strip_tac >>
  Cases_on `analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
    (strip_dalloca_restores fn)`
  >- gvs[fmp_stage_plan_def] >>
  qmatch_asmsub_rename_tac `analyze_fmp_reclaims _ _ _ = SOME plan` >>
  qabbrev_tac `k = fmp_erased_index bb.bb_instructions idx` >>
  `idx < LENGTH bb.bb_instructions /\ (EL idx bb.bb_instructions).inst_opcode <> SETFMP /\
   (lbl,k) IN FDOM plan` by
    (drule_all fmp_stage_plan_lookup >> disch_then (qspec_then `idx` mp_tac) >>
     simp[GSYM markerTheory.Abbrev_def, FLOOKUP_DEF] >>
     Cases_on `idx < LENGTH bb.bb_instructions` >>
     Cases_on `(EL idx bb.bb_instructions).inst_opcode = SETFMP` >>
     Cases_on `(lbl,k) IN FDOM plan` >> simp[]) >>
  drule_all fmp_erased_index_insts >> simp[GSYM markerTheory.Abbrev_def] >> strip_tac >>
  drule fmpReclaimPropsTheory.analyze_fmp_reclaims_checked >>
  simp[fmp_reclaim_plan_ok_def] >> strip_tac >>
  first_x_assum (qspec_then `(lbl,k)` mp_tac) >>
  simp[fmp_reclaim_entry_ok_def, fmp_strip_lookup_block, AllCaseEqs()] >>
  Cases_on `FLOOKUP plan (lbl,k)` >- gvs[flookup_thm] >>
  disch_then (qspec_then `x` mp_tac) >> simp[] >>
  Cases_on `fmp_base_analyze (fn_insts (strip_dalloca_restores fn))` >> simp[] >>
  Cases_on `fmp_reclaim_states infos (strip_dalloca_restores fn)` >> simp[] >>
  rename1 `fmp_reclaim_states _ _ = SOME states` >>
  Cases_on `df_at NONE states lbl k` >> simp[] >>
  strip_tac >> drule fmp_reclaim_step_point >> simp[]
QED

Theorem fmp_control_width_one:
  (!j. j < n ==> ~((lbl,j) IN FDOM plan) /\
    (EL j xs).inst_opcode <> DALLOCA) ==>
  SUM (GENLIST (\j. (if (lbl,j) IN FDOM plan then 1 else 0) +
    (if (EL j xs).inst_opcode = DALLOCA then 4 else 1)) n) = n
Proof
  Induct_on `n` >> simp[GENLIST, SUM_SNOC] >>
  rpt strip_tac >>
  `SUM (GENLIST (\j. (if (lbl,j) IN FDOM plan then 1 else 0) +
    (if (EL j xs).inst_opcode = DALLOCA then 4 else 1)) n) = n` by
    (first_x_assum irule >> simp[]) >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[] >>
  gvs[]
QED

Theorem fmp_control_tidx_lower:
  LENGTH (FILTER (\i. i.inst_opcode <> SETFMP) (TAKE idx xs)) <=
  fmp_stage_tidx plan root lbl xs idx
Proof
  qspec_tac (`root`, `root`) >>
  Induct_on `idx`
  >- simp[fmp_stage_tidx_def] >>
  gen_tac >>
  `fmp_stage_tidx plan NONE lbl xs idx <= fmp_stage_tidx plan root lbl xs idx` by
    simp[fmp_stage_tidx_def] >>
  first_x_assum (qspec_then `NONE` assume_tac) >>
  Cases_on `idx < LENGTH xs`
  >- (drule fmp_erased_index_suc >> strip_tac >>
      qpat_x_assum `LENGTH (FILTER _ (TAKE _ _)) <= _`
        (assume_tac o REWRITE_RULE [GSYM fmp_erased_index_def]) >>
      simp[GSYM fmp_erased_index_def] >>
      Cases_on `(EL idx xs).inst_opcode = SETFMP` >>
      Cases_on `(EL idx xs).inst_opcode = DALLOCA` >>
      Cases_on `(lbl,idx) IN FDOM plan` >>
      gvs[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >> decide_tac) >>
  fs[TAKE_LENGTH_TOO_LONG, fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
  irule arithmeticTheory.LESS_EQ_TRANS >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem fmp_control_entry_prefix:
  split_fmp_entry fn = SOME (FmpEntryLayout users retpc tail) /\
  fn_entry_label fn = SOME lbl /\ lookup_block lbl fn.fn_blocks = SOME bb ==>
  ?prefix. bb.bb_instructions = prefix ++ tail /\
    LENGTH prefix = LENGTH users + LENGTH (OPTION_TO_LIST retpc) /\
    EVERY (\i. is_param_opcode i.inst_opcode) prefix /\
    FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions = prefix
Proof
  strip_tac >>
  `no_param_insts tail` by
    (fs[split_fmp_entry_def, AllCaseEqs()] >>
     metis_tac[fmp_split_tail_no_param]) >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule split_fmp_entry_parameter_prefix >> strip_tac >>
  `bb = entry` by gvs[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm] >>
  `OPTION_TO_LIST retpc = option_CASE retpc [] (\i. [i])` by
    (Cases_on `retpc` >> simp[OPTION_TO_LIST_def]) >>
  `EVERY (\i. is_param_opcode i.inst_opcode) (users ++ OPTION_TO_LIST retpc)` by
    (fs[EVERY_MEM, is_param_opcode_iff] >> metis_tac[]) >>
  `FILTER (\i. is_param_opcode i.inst_opcode) tail = []` by
    fs[FILTER_EQ_NIL, no_param_insts_def, EVERY_MEM] >>
  qexists_tac `users ++ OPTION_TO_LIST retpc` >>
  simp[FILTER_APPEND] >>
  pure_rewrite_tac[GSYM FILTER_APPEND] >>
  rewrite_tac[FILTER_EQ_ID] >>
  metis_tac[]
QED

Theorem fmp_control_prefix_opcode:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  split_fmp_entry fn = SOME layout /\
  j < (if fn_entry_label fn = SOME lbl then
         LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
       else phi_prefix_length bb.bb_instructions) ==>
  j < LENGTH bb.bb_instructions /\
  (is_param_opcode (EL j bb.bb_instructions).inst_opcode \/
   (EL j bb.bb_instructions).inst_opcode = PHI)
Proof
  strip_tac >>
  Cases_on `fn_entry_label fn = SOME lbl` >> fs[]
  >- (Cases_on `layout` >>
      drule_all fmp_control_entry_prefix >> strip_tac >>
      fs[EL_APPEND1, EVERY_EL] >> decide_tac) >>
  conj_tac
  >- (irule arithmeticTheory.LESS_LESS_EQ_TRANS >>
      goal_assum (drule_at Any) >> simp[venomExecProofsTheory.phi_prefix_length_le]) >>
  metis_tac[venomExecProofsTheory.phi_prefix_length_el_phi]
QED

Theorem fmp_decode_prefix_erased:
  lookup_block lbl fn.fn_blocks = SOME bb /\ split_fmp_entry fn = SOME layout /\
  n = (if fn_entry_label fn = SOME lbl then
         LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
       else phi_prefix_length bb.bb_instructions) /\ n <= lo ==>
  n <= fmp_erased_index bb.bb_instructions lo
Proof
  strip_tac >>
  `!j. j < n ==> j < LENGTH bb.bb_instructions /\
    (is_param_opcode (EL j bb.bb_instructions).inst_opcode \/
     (EL j bb.bb_instructions).inst_opcode = PHI)` by
    (gen_tac >> disch_tac >> irule fmp_control_prefix_opcode >> metis_tac[]) >>
  `n <= LENGTH bb.bb_instructions` by
    (spose_not_then assume_tac >>
     `LENGTH bb.bb_instructions < n` by decide_tac >>
     `LENGTH bb.bb_instructions < LENGTH bb.bb_instructions` by metis_tac[] >>
     decide_tac) >>
  qpat_x_assum `n = if _ then _ else _` kall_tac >>
  `EVERY (\i. i.inst_opcode <> SETFMP) (TAKE n bb.bb_instructions)` by
    (simp[EVERY_EL, LENGTH_TAKE_EQ] >> gen_tac >> disch_tac >>
     rename1 `i < n` >>
     `is_param_opcode (EL i bb.bb_instructions).inst_opcode \/
      (EL i bb.bb_instructions).inst_opcode = PHI` by metis_tac[] >>
     fs[EL_TAKE, is_param_opcode_iff]) >>
  mp_tac (Q.INST [`prefix` |-> `TAKE n bb.bb_instructions`,
                 `tail` |-> `DROP n bb.bb_instructions`, `j` |-> `lo`]
    fmpRestoreErasePlanTheory.fmp_erased_index_kept_prefix) >>
  simp[TAKE_DROP, LENGTH_TAKE_EQ] >> decide_tac
QED

Theorem fmp_control_source_root:
  fn_is_context_entry ctx fn /\ lookup_block lbl fn.fn_blocks = SOME bb ==>
  fmp_stage_root_at infos ctx fn lbl =
    if fn.fn_fmp_signature = NONE /\
       (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
                     info.fi_needs_fmp /\
                     fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
                     MEM lbl labels) /\
       IS_SOME (split_fmp_entry fn)
    then SOME (lbl,
      if fn_entry_label fn = SOME lbl then
        LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
      else phi_prefix_length bb.bb_instructions)
    else NONE
Proof
  strip_tac >>
  Cases_on `FLOOKUP infos fn.fn_name` >>
  Cases_on `fn.fn_fmp_signature` >>
  simp[fmp_stage_root_at_def, fmp_stage_roots_def, fmp_stage_root_def,
       alistTheory.ALOOKUP_def] >>
  rename1 `FLOOKUP infos fn.fn_name = SOME info` >>
  Cases_on `info.fi_needs_fmp` >> simp[] >>
  Cases_on `split_fmp_entry fn`
  >- (Cases_on `fn.fn_blocks` >> simp[alistTheory.ALOOKUP_def]) >>
  rename1 `split_fmp_entry fn = SOME layout` >> Cases_on `layout` >>
  rename1 `split_fmp_entry fn = SOME (FmpEntryLayout users retpc tail)` >>
  drule split_fmp_entry_reconstruct >> strip_tac >> simp[] >>
  Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)` >> simp[] >>
  rename1 `fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels` >>
  `!ls (pos : string -> num). ALOOKUP (MAP (\l. (l,pos l)) ls) lbl =
    if MEM lbl ls then SOME (pos lbl) else NONE` by
    (Induct >> simp[alistTheory.ALOOKUP_def] >>
     gen_tac >> Cases_on `lbl = h` >> simp[]) >>
  first_x_assum (qspecl_then [`labels`,
    `\l. if l = entry.bb_label then LENGTH users + LENGTH (OPTION_TO_LIST retpc)
         else case lookup_block l (entry::rest) of
                SOME b => phi_prefix_length b.bb_instructions | NONE => 0`]
    mp_tac) >>
  disch_then (fn th => once_rewrite_tac[BETA_RULE th]) >>
  Cases_on `MEM lbl labels` >> simp[] >>
  reverse (Cases_on `lbl = entry.bb_label`)
  >- (`fn_entry_label fn <> SOME lbl` by
        (simp[fn_entry_label_def, entry_block_def] >> metis_tac[]) >> fs[]) >>
  `fn_entry_label fn = SOME lbl` by simp[fn_entry_label_def, entry_block_def] >>
  drule_all fmp_control_entry_prefix >> simp[]
QED

(* A removed SETFMP would require a DALLOCA that survives the strip. *)
Theorem no_raw_fmp_ops_unstrip[local]:
  pre_fmp_syntax_ok fn /\ no_raw_fmp_ops (strip_dalloca_restores fn) ==>
  no_raw_fmp_ops fn
Proof
  simp[no_raw_fmp_ops_def, strip_dalloca_restores_insts, MEM_FILTER] >>
  rpt strip_tac >>
  rename1 `MEM inst (fn_insts fn)` >>
  `inst.inst_opcode = SETFMP` by metis_tac[] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  rename1 `alloc.inst_opcode = DALLOCA` >>
  `MEM alloc (fn_insts fn)` by metis_tac[MEM_FILTER, MEM] >>
  qpat_x_assum `!i. i.inst_opcode <> SETFMP /\ MEM i (fn_insts fn) ==> _`
    (qspec_then `alloc` mp_tac) >> simp[is_raw_fmp_opcode_def]
QED

Theorem fmp_control_unlowered_no_raw:
  fmp_stage_lowered infos ctx runner fn fn' /\
  ~(fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp)) ==>
  no_raw_fmp_ops fn
Proof
  simp[fmp_stage_lowered_def] >> strip_tac >>
  irule no_raw_fmp_ops_unstrip >> simp[] >>
  `(strip_dalloca_restores fn).fn_fmp_signature = fn.fn_fmp_signature` by
    simp[strip_dalloca_restores_def] >>
  gvs[fmp_lower_function_with_info_def, AllCaseEqs()] >>
  irule fmp_no_need_input_no_raw >> simp[] >>
  qexistsl_tac [`strip_ctx_dalloca_restores ctx`, `info`, `infos`] >> simp[]
QED

(* Relate the checked layout to the raw entry named by the source root. *)
Theorem fmp_control_raw_root_layout:
  erase_dalloca_restores infos fn = strip_dalloca_restores fn /\
  wf_function (strip_dalloca_restores fn) /\
  FLOOKUP infos fn.fn_name = SOME info /\
  split_fmp_entry (strip_dalloca_restores fn) = SOME (FmpEntryLayout users oldpc suffix) /\
  fmp_make_root_layout (strip_ctx_dalloca_restores ctx) (strip_dalloca_restores fn)
    info runner s = SOME (FmpRootLayout n root newpc s') /\
  fmp_stage_root infos ctx fn = SOME (lbl,rp) /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  ?rest raw_tail.
    fn.fn_blocks = bb::rest /\ bb.bb_label = lbl /\
    split_fmp_entry fn = SOME (FmpEntryLayout users oldpc raw_tail) /\
    bb.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ raw_tail /\
    rp = LENGTH users + LENGTH (OPTION_TO_LIST oldpc) /\
    (~fn_is_context_entry ctx fn ==> oldpc <> NONE)
Proof
  strip_tac >> drule_all fmp_checked_split_raw_entry >> strip_tac >>
  `info.fi_needs_fmp /\ lbl = bb'.bb_label /\
   rp = (if fn_is_context_entry ctx fn then LENGTH users + LENGTH (OPTION_TO_LIST oldpc)
         else SUC (LENGTH users))` by
    gvs[fmp_stage_root_def, AllCaseEqs()] >>
  `bb = bb'` by gvs[lookup_block_def, FIND_thm] >>
  `~fn_is_context_entry ctx fn ==> oldpc <> NONE` by
    (strip_tac >> Cases_on `oldpc` >> gvs[fmp_make_root_layout_def]) >>
  Cases_on `fn_is_context_entry ctx fn` >>
  Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def]
QED

Theorem fmp_control_seeded_entry_users[local]:
  installed.bb_label = lbl /\
  installed.bb_instructions = users ++ tail /\
  EVERY (\i. i.inst_opcode = PARAM) users ==>
  ?bb' tail'.
    lookup_block lbl (fmp_install_entry_roots lbl roots (installed::rest)) = SOME bb' /\
    bb'.bb_instructions = users ++ tail'
Proof
  strip_tac >>
  Cases_on `FLOOKUP roots lbl`
  >- (qexistsl_tac [`installed`, `tail`] >>
      simp[fmp_install_entry_roots_def, lookup_block_def, FIND_thm]) >>
  `FILTER (\i. is_param_opcode i.inst_opcode) users = users` by
    (simp[FILTER_EQ_ID, EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `EVERY _ users` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `i` mp_tac) >> simp[is_param_opcode_def]) >>
  qabbrev_tac `k = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) tail)` >>
  qexistsl_tac [
    `installed with bb_instructions := users ++ TAKE k tail ++ [x] ++ DROP k tail`,
    `TAKE k tail ++ [x] ++ DROP k tail`] >>
  simp[fmp_install_entry_roots_def, lookup_block_def, FIND_thm,
       FILTER_APPEND_DISTRIB, rich_listTheory.TAKE_APPEND2, DROP_APPEND,
       DROP_LENGTH_TOO_LONG, GSYM markerTheory.Abbrev_def]
QED

Theorem fmp_control_kept_prefix:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\
  FLOOKUP infos fn.fn_name = SOME info /\
  (info.fi_needs_fmp \/ info.fi_publishes_fmp) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  fmp_stage_root infos ctx fn = SOME (lbl,rp) /\ idx < rp /\
  (EL idx bb.bb_instructions).inst_opcode <> RETPC_PARAM ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    idx < LENGTH bb'.bb_instructions /\
    EL idx bb'.bb_instructions = EL idx bb.bb_instructions /\
    (!j. j <= idx ==> ~((lbl,j) IN FDOM (fmp_stage_plan infos ctx fn)) /\
      (EL j bb.bb_instructions).inst_opcode <> DALLOCA)
Proof
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  drule_all fmp_control_rewrite >> strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by
    gvs[analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by
    fs[fmp_stage_lowered_def] >>
  qpat_x_assum `efn = strip_dalloca_restores fn` SUBST_ALL_TAC >>
  qpat_x_assum `ectx = strip_ctx_dalloca_restores ctx` SUBST_ALL_TAC >>
  drule_all fmp_control_raw_root_layout >> strip_tac >>
  `idx < LENGTH users` by
    (Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def] >>
     Cases_on `idx < LENGTH users` >> simp[] >>
     `idx = LENGTH users` by decide_tac >>
     drule split_fmp_entry_retpc_opcode >> strip_tac >> gvs[EL_APPEND_EQN]) >>
  drule split_fmp_entry_users >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  drule fmp_lower_blocks_preserves_labels >> strip_tac >>
  `entry.bb_label = lbl` by gvs[strip_dalloca_restores_def] >>
  `entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def]) >>
  `?installed itail. out = installed::rest' /\ installed.bb_label = lbl /\
       installed.bb_instructions = users ++ itail` by
    (drule_all fmp_install_root_exact_prefix >> strip_tac >> gvs[] >>
     Cases_on `fn_is_context_entry ctx fn` >> simp[]) >>
  `THE (fn_entry_label fn) = lbl` by simp[fn_entry_label_def, entry_block_def] >>
  drule_all fmp_control_seeded_entry_users >>
  disch_then (qspecl_then [`roots`, `rest'`] strip_assume_tac) >>
  qexists_tac `bb'` >> simp[EL_APPEND1] >>
  gen_tac >> disch_tac >>
  `j < LENGTH users` by decide_tac >>
  `(EL j users).inst_opcode = PARAM` by
    (qpat_assum `EVERY _ users` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
     disch_then (qspec_then `j` mp_tac) >> simp[]) >> simp[] >>
  qabbrev_tac `ebb = bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  `(strip_dalloca_restores fn).fn_blocks = ebb::MAP
    (\b. b with bb_instructions := FILTER (\i. i.inst_opcode <> SETFMP) b.bb_instructions)
    rest /\ ebb.bb_label = lbl` by simp[strip_dalloca_restores_def, Abbr `ebb`] >>
  mp_tac (Q.INST [`fn` |-> `strip_dalloca_restores fn`,
    `ctx` |-> `strip_ctx_dalloca_restores ctx`, `entry` |-> `ebb`,
    `rest` |-> `MAP (\b. b with bb_instructions :=
        FILTER (\i. i.inst_opcode <> SETFMP) b.bb_instructions) rest`]
      fmp_control_prefix_plan_absent) >>
  simp[] >>
  disch_then (qspec_then `fmp_erased_index bb.bb_instructions j` mp_tac) >>
  `fmp_erased_index bb.bb_instructions j <= j` by
    (pure_rewrite_tac[fmp_erased_index_def] >>
     irule arithmeticTheory.LESS_EQ_TRANS >>
     qexists_tac `LENGTH (TAKE j bb.bb_instructions)` >>
     simp[LENGTH_FILTER_LEQ, LENGTH_TAKE_EQ] >> decide_tac) >>
  `fmp_erased_index bb.bb_instructions j < LENGTH users + LENGTH (OPTION_TO_LIST oldpc)` by
    decide_tac >>
  drule_all fmp_stage_plan_lookup >>
  disch_then (qspec_then `j` assume_tac) >>
  simp[] >> disch_tac >>
  irule (iffLR (CONJUNCT1 (SPEC_ALL flookup_thm))) >> simp[]
QED

Theorem fmp_control_kept_suffix[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\ MEM bb fn.fn_blocks /\
  fn.fn_fmp_signature = NONE /\
  (?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\
  idx < LENGTH bb.bb_instructions /\
  ~MEM (EL idx bb.bb_instructions).inst_opcode
    [DALLOCA; DRET; GETFMP; SETFMP; RETFMP; INVOKE] /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
           bb.bb_label = rl ==> rp <= idx) ==>
  ?bb' p q.
    lookup_block bb.bb_label fn'.fn_blocks = SOME bb' /\
    p = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
          (if fn_is_context_entry ctx fn then NONE
           else fmp_stage_root infos ctx fn)
          bb.bb_label bb.bb_instructions idx +
        (if (bb.bb_label,idx) IN FDOM (fmp_stage_plan infos ctx fn)
         then 1 else 0) /\
    q = p +
        (if fn_is_context_entry ctx fn /\
            (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
                           info.fi_needs_fmp /\
                           fmp_entry_root_blocks infos (strip_dalloca_restores fn) =
                             SOME labels /\
                           MEM bb.bb_label labels) /\
            (if fn_entry_label fn = SOME bb.bb_label then
               LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode)
                              bb'.bb_instructions)
             else phi_prefix_length bb'.bb_instructions) <= p
         then 1 else 0) /\
    q < LENGTH bb'.bb_instructions /\
    EL q bb'.bb_instructions = EL idx bb.bb_instructions
Proof
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  `idx <= LENGTH bb.bb_instructions` by decide_tac >>
  drule_all fmp_stage_tidx_code >> strip_tac >>
  `(EL idx bb.bb_instructions).inst_opcode <> SETFMP` by fs[] >>
  qpat_x_assum `ectx = _` SUBST_ALL_TAC >>
  qpat_x_assum `efn = _` SUBST_ALL_TAC >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule venomExecProofsTheory.MEM_lookup_block >> simp[] >>
     drule fmp_control_analyzed_labels >> simp[GSYM fn_labels_def]) >>
  drule_all fmp_stage_plan_lookup >>
  disch_then (qspec_then `idx` assume_tac) >>
  `(bb.bb_label,eidx) IN FDOM plan <=>
    (bb.bb_label,idx) IN FDOM (fmp_stage_plan infos ctx fn)` by
    (qpat_x_assum `FLOOKUP (fmp_stage_plan _ _ _) _ = _` mp_tac >>
     simp[] >> metis_tac[flookup_thm]) >>
  drule_all fmp_erased_index_insts >> strip_tac >>
  `DROP eidx (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) =
   EL idx bb.bb_instructions ::
   DROP (SUC eidx) (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions)` by
    simp[Once DROP_CONS_EL] >>
  qpat_x_assum `DROP eidx (FILTER _ _) = _` SUBST_ALL_TAC >>
  drule_all fmp_control_walk_kept_head >> strip_tac >>
  qmatch_asmsub_abbrev_tac `DROP m xs = code` >>
  qmatch_asmsub_abbrev_tac `r < LENGTH code` >>
  `m + r < LENGTH xs` by
    (qpat_assum `r < LENGTH code` mp_tac >>
     qpat_assum `DROP m xs = code` (fn th => pure_rewrite_tac[GSYM th]) >>
     simp[NoAsms, LENGTH_DROP] >> decide_tac) >>
  `EL (m + r) xs = EL idx bb.bb_instructions` by
    (qpat_assum `EL r code = _` mp_tac >>
     qpat_assum `DROP m xs = code` (fn th => pure_rewrite_tac[GSYM th]) >>
     `r + m < LENGTH xs` by decide_tac >>
     simp[EL_DROP, arithmeticTheory.ADD_COMM, IgnAsm `xs = _`]) >>
  qabbrev_tac `p:num = m + r` >>
  `p < LENGTH xs /\ EL p xs = EL idx bb.bb_instructions` by
    simp[Abbr `p`, IgnAsm `xs = _`] >>
  reverse (Cases_on `fn_is_context_entry ctx fn /\
    (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
       info.fi_needs_fmp /\
       fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
       MEM bb.bb_label labels)`)
  >- (qexistsl [`bb'`, `p`, `p`] >>
      gvs[Abbr `p`, Abbr `m`, Abbr `r`] >> metis_tac[]) >>
  `IS_SOME (fn_entry_label fn)` by
    (Cases_on `fn.fn_blocks` >> fs[fn_entry_label_def, entry_block_def]) >>
  `bb.bb_label = THE (fn_entry_label fn) <=>
     fn_entry_label fn = SOME bb.bb_label` by
    (Cases_on `fn_entry_label fn` >> fs[] >> metis_tac[]) >>
  `n <= LENGTH bb'.bb_instructions` by
    (Cases_on `fn_entry_label fn = SOME bb.bb_label` >>
     fs[rich_listTheory.LENGTH_FILTER_LEQ, venomExecProofsTheory.phi_prefix_length_le]) >>
  `!ys : instruction list. !k j. k <= LENGTH ys /\
      j < LENGTH (TAKE k ys ++ DROP (SUC k) ys) ==>
      j + (if k <= j then 1 else 0) < LENGTH ys /\
      EL (j + (if k <= j then 1 else 0)) ys =
        EL j (TAKE k ys ++ DROP (SUC k) ys)` by
    (POP_ASSUM_LIST (K ALL_TAC) >> rpt gen_tac >> strip_tac >> Cases_on `j < k`
     >- (`~(k <= j)` by decide_tac >> `j < LENGTH ys` by decide_tac >>
         simp[EL_APPEND_EQN, EL_TAKE]) >>
     `k <= j` by decide_tac >>
     `(j - k) + SUC k = j + 1` by decide_tac >>
     `j + 1 < LENGTH ys` by
       (qpat_x_assum `j < LENGTH (_ ++ _)` mp_tac >>
        simp[LENGTH_APPEND, LENGTH_TAKE, LENGTH_DROP] >> decide_tac) >>
     simp[EL_APPEND_EQN, EL_DROP]) >>
  `xs = TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions` by
    simp[IgnAsm `n = _`] >>
  `p + (if n <= p then 1 else 0) < LENGTH bb'.bb_instructions /\
   EL (p + (if n <= p then 1 else 0)) bb'.bb_instructions = EL idx bb.bb_instructions` by
    (qpat_assum `!ys k j. _` (qspecl_then [`bb'.bb_instructions`, `n`, `p`] mp_tac) >>
     qpat_assum `xs = TAKE _ _ ++ DROP _ _` (fn th => pure_rewrite_tac[GSYM th]) >>
     simp[IgnAsm `xs = _`, IgnAsm `n = _`]) >>
  qexistsl [`bb'`, `p`, `p + (if n <= p then 1 else 0)`] >>
  gvs[Abbr `p`, Abbr `m`, Abbr `r`]
QED

(* Why: an instruction the lowering keeps as itself (every opcode but
   DALLOCA, INVOKE and RETPC_PARAM, which it rewrites, and the raw FMP
   ones, which row 3 has none of) sits in the target block at the control
   map's index, past its point's restore if it has one.  Before the root
   the target's prefix is the source's user parameters. *)
Theorem fmp_control_tidx_unexpanded:
  (!j. j < idx ==> (lbl,j) NOTIN FDOM plan /\
      (EL j insts).inst_opcode <> SETFMP /\ (EL j insts).inst_opcode <> DALLOCA) /\
  (!rl rp. root = SOME (rl,rp) /\ lbl = rl ==> idx < rp) ==>
  fmp_stage_tidx plan root lbl insts idx = idx
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[fmp_stage_tidx_def] >> qmatch_goalsub_abbrev_tac `GENLIST width idx` >>
  `GENLIST width idx = GENLIST (K 1) idx` by
    (irule GENLIST_CONG >> simp[Abbr `width`] >> rpt strip_tac >>
     qpat_assum `!j. j < idx ==> _` drule >> simp[]) >>
  Cases_on `root`
  >- simp[combinatoricsTheory.SUM_GENLIST_K] >>
  rename1 `SOME point = SOME (_,_)` >> PairCases_on `point` >>
  gvs[combinatoricsTheory.SUM_GENLIST_K] >> rw[] >> fs[] >> decide_tac
QED

Theorem fmp_control_before_root_params[local]:
  fmp_stage_root infos ctx fn = SOME (lbl,rp) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ idx < rp ==>
  (!j. j < idx ==> (EL j bb.bb_instructions).inst_opcode <> SETFMP) /\
  (fn_is_context_entry ctx fn ==>
    fn_entry_label fn = SOME lbl /\
    LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) bb.bb_instructions) = rp)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `fmp_stage_root _ _ _ = _` mp_tac >>
  simp[fmp_stage_root_def, AllCaseEqs()] >> strip_tac >>
  `fn_entry_label fn = SOME lbl` by gvs[fn_entry_label_def, entry_block_def] >>
  qpat_x_assum `_ = FmpEntryLayout _ _ _` SUBST_ALL_TAC >>
  drule_all fmp_control_entry_prefix >> strip_tac >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `j < LENGTH prefix` by (Cases_on `fn_is_context_entry ctx fn` >> fs[] >> decide_tac) >>
  simp[EL_APPEND1] >> fs[EVERY_EL] >>
  `is_param_opcode (EL j prefix).inst_opcode` by simp[] >>
  Cases_on `(EL j prefix).inst_opcode = SETFMP` >> fs[is_param_opcode_iff]
QED

Theorem fmp_control_param_count[local]:
  !xs : instruction list.
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) xs) =
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) xs) +
    LENGTH (FILTER (\i. i.inst_opcode = FMP_PARAM) xs) +
    LENGTH (FILTER (\i. i.inst_opcode = RETPC_PARAM) xs)
Proof
  Induct >- simp[] >> gen_tac >>
  Cases_on `h.inst_opcode` >> fs[is_param_opcode_iff] >> decide_tac
QED

Theorem fmp_control_indexed_param_cut[local]:
  fmp_lower_indexed infos ctx runner lbl k sp rs
    (FILTER (\i. i.inst_opcode <> SETFMP) xs) = SOME (code,left,sp') ==>
  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) code) =
  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) xs)
Proof
  strip_tac >>
  simp[fmp_control_param_count] >>
  `!op. MEM op [PARAM; FMP_PARAM; RETPC_PARAM] ==>
    FILTER (\i. i.inst_opcode = op) code = FILTER (\i. i.inst_opcode = op) xs` by
    (rpt strip_tac >>
     `MEM op [GAS; PHI; PARAM; RETPC_PARAM; FMP_PARAM] /\ op <> SETFMP` by fs[] >>
     drule_all fmpStepRewriteTheory.fmp_lower_indexed_retained_opcodes >>
     disch_then SUBST1_TAC >> simp[FILTER_FILTER, CONJ_COMM] >>
     AP_THM_TAC >> AP_TERM_TAC >> ABS_TAC >> metis_tac[]) >>
  simp[]
QED

Theorem fmp_control_indexed_phi_cut[local]:
  !xs k s rs ys left s'.
    fmp_lower_indexed infos ctx runner lbl k s rs xs = SOME (ys,left,s') /\
    (!j b. j < phi_prefix_length xs ==> ~MEM ((lbl,k+j),b) rs) ==>
    phi_prefix_length ys = phi_prefix_length xs
Proof
  Induct >- simp[fmp_lower_indexed_def, phi_prefix_length_def] >>
  rpt gen_tac >> simp[fmpLowerIndexedPropsTheory.fmp_lower_indexed_cons] >>
  strip_tac >> gvs[] >>
  Cases_on `h.inst_opcode = PHI`
  >- (`!b. ~MEM ((lbl,k),b) rs` by
        (qpat_assum `!j b. j < phi_prefix_length (h::xs) ==> _`
           (qspec_then `0` assume_tac) >> fs[phi_prefix_length_def]) >>
      drule fmpStepTraversalTheory.fmp_select_point_restores_absent >> strip_tac >>
      gvs[fmp_emit_restores_def] >>
      drule fmpStepRewriteOriginTheory.fmp_lower_inst_phi >> simp[] >>
      strip_tac >> gvs[phi_prefix_length_def] >>
      first_x_assum irule >> goal_assum (drule_at Any) >>
      rpt gen_tac >> strip_tac >>
      qpat_assum `!j b. j < SUC (phi_prefix_length xs) ==> _`
        (qspecl_then [`SUC j`, `b`] assume_tac) >> fs[arithmeticTheory.ADD_CLAUSES]) >>
  drule fmpStepRewriteOriginTheory.fmp_lower_inst_phi >> simp[] >> strip_tac >>
  drule fmpStepRewriteSupplyTheory.fmp_lower_inst_terminal >> strip_tac >>
  drule fmpStepRewriteOriginTheory.fmp_emit_restores_not_phi >> strip_tac >>
  Cases_on `prefix` >> Cases_on `head` >> gvs[phi_prefix_length_def]
QED

(* Read both cuts at the actual block before seed insertion. *)
Theorem fmp_control_seeded_cut:
  fmp_stage_lowered infos ctx runner fn fn' /\ fn.fn_fmp_signature = NONE /\
  fn_is_context_entry ctx fn /\ FLOOKUP infos fn.fn_name = SOME info /\
  info.fi_needs_fmp /\ fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
  MEM lbl labels /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME target ==>
  (if fn_entry_label fn = SOME lbl then
     LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) target.bb_instructions)
   else phi_prefix_length target.bb_instructions) =
  (if fn_entry_label fn = SOME lbl then
     LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
   else phi_prefix_length bb.bb_instructions)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule fmp_control_rewrite >> disch_then (qspec_then `info` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  `fn_is_context_entry ectx efn /\ fn_entry_label efn = fn_entry_label fn` by simp[] >>
  `efn.fn_fmp_signature = NONE /\ FLOOKUP infos efn.fn_name = SOME info` by
    simp[strip_dalloca_restores_def] >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule_all fmp_control_root_layout >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  `blocks = out` by
    (`root = NONE /\ newpc = oldpc` by metis_tac[] >>
     `entry'.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
       (Cases_on `oldpc` >> fs[OPTION_TO_LIST_def]) >>
     fs[] >> drule_all fmp_control_install_no_root >> simp[]) >>
  `fmp_entry_root_blocks infos efn = SOME labels` by simp[] >>
  qpat_x_assum `if fn_is_context_entry ectx efn /\ _ then _ else _` mp_tac >>
  simp[] >> strip_tac >>
  `?r. FLOOKUP roots lbl = SOME r` by
    (drule fmp_entry_roots_domain >> disch_then (qspec_then `lbl` mp_tac) >>
     Cases_on `FLOOKUP roots lbl` >> fs[]) >>
  `!r. FLOOKUP roots lbl = SOME r ==> r.inst_opcode = INITIAL_FMP` by
    (rpt strip_tac >> drule_all fmp_make_entry_roots_bound >>
     disch_then (qspec_then `0` strip_assume_tac) >> simp[]) >>
  qabbrev_tac `ebb = bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  `lookup_block lbl efn.fn_blocks = SOME ebb` by
    (qpat_assum `efn = _` SUBST1_TAC >> simp[fmp_strip_lookup_block, Abbr `ebb`]) >>
  `MEM ebb efn.fn_blocks /\ ebb.bb_label = lbl` by
    metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  drule_all fmp_control_checked_walk >> strip_tac >>
  `lookup_block lbl out = SOME (ebb with bb_instructions := code)` by metis_tac[] >>
  drule_all fmp_control_entry_seed_view >>
  disch_then (qspec_then `THE (fn_entry_label efn)` strip_assume_tac) >>
  `post = target` by
    (qpat_assum `lookup_block lbl fn'.fn_blocks = SOME target` mp_tac >>
     qpat_assum `fn'.fn_blocks = _` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `lookup_block lbl (fmp_install_entry_roots _ _ _) = SOME post`
       (fn th => pure_rewrite_tac[th, optionTheory.SOME_11]) >> simp[]) >>
  qpat_x_assum `case FLOOKUP roots lbl of NONE => _ | SOME _ => _` mp_tac >>
  qpat_assum `FLOOKUP roots lbl = SOME r`
    (fn th => pure_rewrite_tac[th, optionTheory.option_case_def, basic_block_accfupds]) >>
  BETA_TAC >> pure_rewrite_tac[combinTheory.K_THM] >> strip_tac >>
  `IS_SOME (fn_entry_label fn)` by
    (Cases_on `fn.fn_blocks` >> fs[fn_entry_label_def, entry_block_def, lookup_block_def]) >>
  `lbl = THE (fn_entry_label fn) <=> fn_entry_label fn = SOME lbl` by
    (Cases_on `fn_entry_label fn` >> fs[] >> metis_tac[]) >>
  `((if lbl = THE (fn_entry_label efn) then
       LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) post.bb_instructions)
     else phi_prefix_length post.bb_instructions) =
    (if lbl = THE (fn_entry_label efn) then
       LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) code)
     else phi_prefix_length code))` by
    (qpat_assum `n = (if _ then LENGTH (FILTER _ code) else _)` (SUBST1_TAC o SYM) >>
     qpat_assum `n = (if _ then LENGTH (FILTER _ post.bb_instructions) else _)`
       (SUBST1_TAC o SYM) >> REFL_TAC) >>
  qpat_x_assum `(if _ then LENGTH (FILTER _ post.bb_instructions) else _) = _` mp_tac >>
  qpat_assum `fn_entry_label efn = _` (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `lbl = THE _ <=> _` (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `post = target` (fn th => pure_rewrite_tac[th]) >>
  Cases_on `fn_entry_label fn = SOME lbl` >> simp[] >> disch_tac
  >- (fs[Abbr `ebb`] >> drule fmp_control_indexed_param_cut >> simp[]) >>
  `wf_function efn` by gvs[analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by fs[fmp_stage_lowered_def] >>
  `wf_function (strip_dalloca_restores fn)` by metis_tac[] >>
  drule_all fmp_control_seed_phi_strip >> strip_tac >>
  `!j b. j < phi_prefix_length ebb.bb_instructions ==> ~MEM ((lbl,j),b) rs0` by
    (rpt strip_tac >>
     `FLOOKUP plan (lbl,j) = SOME b` by metis_tac[] >>
     `j < LENGTH ebb.bb_instructions` by
       (irule arithmeticTheory.LESS_LESS_EQ_TRANS >>
        qexists_tac `phi_prefix_length ebb.bb_instructions` >>
        simp[venomExecProofsTheory.phi_prefix_length_le]) >>
     `MEM ((ebb.bb_label,j),b) (fmp_plan_to_alist efn plan)` by
       simp[MEM_fmp_plan_to_alist_FLOOKUP] >>
     drule_all analyze_fmp_reclaims_not_phi >>
     simp[venomExecProofsTheory.phi_prefix_length_el_phi]) >>
  qpat_x_assum `ebb.bb_label = lbl` SUBST_ALL_TAC >>
  drule fmp_control_indexed_phi_cut >>
  (impl_tac >- (pure_rewrite_tac[arithmeticTheory.ADD_CLAUSES] >> first_assum ACCEPT_TAC)) >>
  disch_then SUBST1_TAC >> simp[Abbr `ebb`]
QED

Theorem fmp_stage_kept_inst:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\ inst = EL idx bb.bb_instructions /\
  ~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM] /\
  pre_fmp_opcode inst.inst_opcode ==>
  ?bb' i shift.
    lookup_block lbl fn'.fn_blocks = SOME bb' /\
    i = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
          (if fn_is_context_entry ctx fn then NONE
           else fmp_stage_root infos ctx fn)
          lbl bb.bb_instructions idx +
        (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0) /\
    shift =
      (if fn_is_context_entry ctx fn /\ fn.fn_fmp_signature = NONE /\
          (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
             info.fi_needs_fmp /\
             fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
             MEM lbl labels) /\
          (if fn_entry_label fn = SOME lbl then
             LENGTH (FILTER (\j. is_param_opcode j.inst_opcode)
                            bb.bb_instructions)
           else phi_prefix_length bb.bb_instructions) <= i
       then 1 else 0) /\
    i + shift < LENGTH bb'.bb_instructions /\
    EL (i + shift) bb'.bb_instructions = inst
Proof
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `inst = _` SUBST_ALL_TAC >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  qpat_x_assum `bb.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
  reverse (Cases_on `fn.fn_fmp_signature = NONE /\
    (?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp))`)
  >- (drule_all fmp_stage_unlowered >> strip_tac >>
      drule_all fmp_control_unlowered_no_raw >> strip_tac >>
      `EVERY (\i. i.inst_opcode <> SETFMP /\ i.inst_opcode <> DALLOCA)
          bb.bb_instructions` by
        (simp[EVERY_MEM] >> rpt strip_tac >>
         `MEM i (fn_insts_blocks fn.fn_blocks)` by
           (irule venomFnInstsProofsTheory.mem_fn_insts_blocks >>
            qexists_tac `bb` >> simp[]) >>
         fs[no_raw_fmp_ops_def, fn_insts_def] >>
         `~is_raw_fmp_opcode i.inst_opcode` by simp[] >>
         qpat_assum `i.inst_opcode = _` SUBST_ALL_TAC >> fs[is_raw_fmp_opcode_def]) >>
      `FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions = bb.bb_instructions` by
        fs[FILTER_EQ_ID, EVERY_MEM] >>
      `fmp_stage_tidx FEMPTY NONE bb.bb_label bb.bb_instructions idx = idx` by
        (irule fmp_control_tidx_unexpanded >> fs[EVERY_EL] >>
         rpt strip_tac >> `j < LENGTH bb.bb_instructions` by decide_tac >> simp[]) >>
      `~(fn.fn_fmp_signature = NONE /\
           (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
              info.fi_needs_fmp /\
              fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
              MEM bb.bb_label labels))` by metis_tac[] >>
      qexistsl [`bb`, `idx`, `0`] >>
      simp[fmp_strip_lookup_block] >> metis_tac[]) >>
  qpat_assum `fn.fn_fmp_signature = NONE /\ _` (CONJUNCTS_THEN assume_tac) >>
  reverse (Cases_on `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
                     bb.bb_label = rl ==> rp <= idx`)
  >- (qpat_x_assum `~(!rl rp. _)` mp_tac >>
      simp[NOT_FORALL_THM] >> strip_tac >>
      `idx < rp` by decide_tac >>
      qpat_assum `?info. _` (qx_choose_then `info` (CONJUNCTS_THEN assume_tac)) >>
      `(EL idx bb.bb_instructions).inst_opcode <> RETPC_PARAM` by fs[] >>
      drule_all fmp_control_kept_prefix >> strip_tac >>
      drule_all fmp_control_before_root_params >> strip_tac >>
      `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
         (if fn_is_context_entry ctx fn then NONE else fmp_stage_root infos ctx fn)
         bb.bb_label bb.bb_instructions idx = idx` by
        (irule fmp_control_tidx_unexpanded >> conj_tac
         >- (Cases_on `fn_is_context_entry ctx fn` >> simp[]) >>
         gen_tac >> disch_tac >> `j <= idx` by decide_tac >>
         qpat_assum `!j. j <= idx ==> _` (qspec_then `j` mp_tac) >> simp[]) >>
      `(bb.bb_label,idx) NOTIN FDOM (fmp_stage_plan infos ctx fn)` by
        (qpat_assum `!j. j <= idx ==> _` (qspec_then `idx` mp_tac) >> simp[]) >>
      `~(rp <= idx)` by decide_tac >>
      qexists_tac `bb'` >> simp[] >> Cases_on `fn_is_context_entry ctx fn` >> fs[]) >>
  `~MEM (EL idx bb.bb_instructions).inst_opcode
     [DALLOCA; DRET; GETFMP; SETFMP; RETFMP; INVOKE]` by
    fs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  drule_all fmp_control_kept_suffix >> strip_tac >>
  `fn_is_context_entry ctx fn /\
     (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
        info.fi_needs_fmp /\
        fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
        MEM bb.bb_label labels) ==>
     (if fn_entry_label fn = SOME bb.bb_label then
        LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) bb'.bb_instructions)
      else phi_prefix_length bb'.bb_instructions) =
     (if fn_entry_label fn = SOME bb.bb_label then
        LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) bb.bb_instructions)
      else phi_prefix_length bb.bb_instructions)` by
    (strip_tac >> drule_all fmp_control_seeded_cut >> simp[]) >>
  qexistsl [`bb'`, `p`, `q - p`] >> simp[IgnAsm `q = _`] >>
  qpat_x_assum `q = _` SUBST_ALL_TAC >>
  Cases_on `fn_is_context_entry ctx fn /\
      (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
        info.fi_needs_fmp /\
        fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
        MEM bb.bb_label labels)` >>
  gvs[] >> metis_tac[]
QED

(* Why: the root counts from rp on, so the source step that reaches rp
   runs it too.  Outside the context entry that step is RETPC_PARAM (the
   lowering puts the root right before it); in a context entry with no
   parameters there is no such step. *)
Theorem fmp_stage_root_crossing:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) /\
  lookup_block rl fn.fn_blocks = SOME bb /\
  SUC idx = rp /\ idx < LENGTH bb.bb_instructions /\
  (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) ==>
  (EL idx bb.bb_instructions).inst_opcode = RETPC_PARAM
Proof
  strip_tac >>
  Cases_on `FLOOKUP infos fn.fn_name` >- gvs[fmp_stage_root_def] >>
  rename1 `FLOOKUP infos fn.fn_name = SOME info` >>
  `fn.fn_fmp_signature = NONE /\ info.fi_needs_fmp` by
    gvs[fmp_stage_root_def, AllCaseEqs()] >>
  drule fmp_control_rewrite >> simp[] >> strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by
    gvs[analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by
    fs[fmp_stage_lowered_def] >>
  drule_all fmp_control_raw_root_layout >> strip_tac >>
  Cases_on `fn_is_context_entry ctx fn`
  >- (drule split_fmp_entry_users >> strip_tac >>
      Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def, entry_fn_no_params_def,
        fn_insts_def, fn_insts_blocks_def, EVERY_APPEND] >-
        (Cases_on `users` >> gvs[is_param_opcode_def]) >>
      drule split_fmp_entry_retpc_opcode >> strip_tac >> fs[is_param_opcode_def]) >>
  Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def, EL_APPEND_EQN] >>
  `idx = LENGTH users` by decide_tac >> gvs[] >>
  drule split_fmp_entry_retpc_opcode >> simp[]
QED

Theorem fmp_root_retpc:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) /\
  split_fmp_entry fn = SOME (FmpEntryLayout users retpc rest) /\
  ~fn_is_context_entry ctx fn ==> retpc <> NONE
Proof
  strip_tac >>
  `?info. FLOOKUP infos fn.fn_name = SOME info /\ fn.fn_fmp_signature = NONE /\
          info.fi_needs_fmp` by
    (qpat_x_assum `fmp_stage_root _ _ _ = SOME _` mp_tac >>
     simp[fmp_stage_root_def, AllCaseEqs()] >>
     Cases_on `FLOOKUP infos fn.fn_name` >> simp[] >> metis_tac[]) >>
  drule fmp_control_rewrite >> disch_then (qspec_then `info` mp_tac) >>
  simp[] >> strip_tac >>
  qpat_assum `split_fmp_entry fn = SOME _`
    (assume_tac o MATCH_MP fmp_split_entry_strip) >>
  Cases_on `retpc` >> fs[fmp_make_root_layout_def, fmp_strip_context_entry] >> gvs[]
QED

Triviality fmp_stage_tidx_erase_step:
  (EL idx insts).inst_opcode = SETFMP /\
  (!rl rp. root = SOME (rl,rp) /\ lbl = rl ==> rp <> SUC idx) ==>
  fmp_stage_tidx plan root lbl insts (SUC idx) =
  fmp_stage_tidx plan root lbl insts idx
Proof
  strip_tac >> simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
  Cases_on `root` >> simp[] >>
  rename1 `SOME pt` >> PairCases_on `pt` >>
  simp[] >> rw[] >> fs[] >> decide_tac
QED

Theorem fmp_stage_source_restore_index:
  fmp_stage_lowered infos ctx runner fn fn' /\
  (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  (EL idx bb.bb_instructions).inst_opcode = SETFMP ==>
  fmp_erased_index bb.bb_instructions (SUC idx) = fmp_erased_index bb.bb_instructions idx /\
  (lbl,idx) NOTIN FDOM (fmp_stage_plan infos ctx fn) /\
  fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root_at infos ctx fn lbl)
    lbl bb.bb_instructions (SUC idx) =
  fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root_at infos ctx fn lbl)
    lbl bb.bb_instructions idx /\
  fmp_stage_before_root infos ctx fn lbl (SUC idx) =
    fmp_stage_before_root infos ctx fn lbl idx /\
  fmp_stage_entry_phase infos ctx fn lbl (SUC idx) =
    fmp_stage_entry_phase infos ctx fn lbl idx
Proof
  strip_tac >>
  `(lbl,idx) NOTIN FDOM (fmp_stage_plan infos ctx fn)` by
    (Cases_on `analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
       (strip_dalloca_restores fn)`
     >- simp[fmp_stage_plan_def] >>
     drule_all fmp_stage_plan_lookup >>
     disch_then (qspec_then `idx` mp_tac) >> simp[FLOOKUP_DEF]) >>
  `!rl rp. fmp_stage_root_at infos ctx fn lbl = SOME (rl,rp) ==> rp <> SUC idx` by
    (reverse (Cases_on `fn_is_context_entry ctx fn`)
     >- (Cases_on `fmp_stage_root infos ctx fn`
         >- simp[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
         rename1 `fmp_stage_root _ _ _ = SOME root` >> PairCases_on `root` >>
         Cases_on `lbl = root0` >>
         simp[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
         strip_tac >>
         `(EL idx bb.bb_instructions).inst_opcode = RETPC_PARAM` by
           (irule fmp_stage_root_crossing >> simp[] >> metis_tac[]) >>
         fs[]) >>
     drule_all fmp_control_source_root >>
     disch_then (qspec_then `infos` SUBST1_TAC) >>
     IF_CASES_TAC >> simp[] >>
     Cases_on `fn_entry_label fn = SOME lbl` >> simp[]
     >- (`FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions = []` by
           (simp[FILTER_EQ_NIL, EVERY_MEM] >> rpt strip_tac >>
            fs[entry_fn_no_params_def, EVERY_MEM, fn_insts_def, fn_insts_blocks_MEM] >>
            metis_tac[venomExecProofsTheory.lookup_block_MEM]) >>
         simp[]) >>
     strip_tac >>
     `idx < phi_prefix_length bb.bb_instructions` by decide_tac >>
     drule venomExecProofsTheory.phi_prefix_length_el_phi >> simp[]) >>
  simp[fmp_erased_index_suc] >>
  conj_tac >- (irule fmp_stage_tidx_erase_step >> simp[] >> metis_tac[]) >>
  Cases_on `fmp_stage_root_at infos ctx fn lbl`
  >- simp[fmp_stage_before_root_def, fmp_stage_entry_phase_def] >>
  rename1 `fmp_stage_root_at _ _ _ _ = SOME p` >> PairCases_on `p` >>
  `p1 <= SUC idx <=> p1 <= idx` by
    (`p1 <> SUC idx` by metis_tac[] >> decide_tac) >>
  simp[fmp_stage_before_root_def, fmp_stage_entry_phase_def] >>
  `SUC idx < p1 <=> idx < p1` by
    (`p1 <> SUC idx` by metis_tac[] >> decide_tac) >>
  simp[]
QED
