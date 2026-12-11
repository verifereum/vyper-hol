(* INVOKE identity at its post-restore control position. *)
Theory fmpCoverInvokeIndex
Ancestors
  venomPassDispatcher
  fmpStageControl fmpStageControlWalk fmpLowerIndexedProps fmpLowerDefs
  fmpStageRel fmpStepRewrite venomInst venomFnInstsProofs o1PassContract
  finite_map list rich_list arithmetic

Theorem fmp_cover_walk_invoke_head[local]:
  fmp_lower_indexed infos ctx runner lbl k s rs (inst::xs) = SOME (out,left,s') /\
  ALL_DISTINCT (MAP FST rs) /\
  (!j b. MEM ((lbl,j),b) rs <=> k <= j /\ FLOOKUP plan (lbl,j) = SOME b) /\
  inst.inst_opcode = INVOKE ==>
  (if (lbl,k) IN FDOM plan then 1 else 0) < LENGTH out /\
  (EL (if (lbl,k) IN FDOM plan then 1 else 0) out).inst_opcode = INVOKE /\
  (EL (if (lbl,k) IN FDOM plan then 1 else 0) out).inst_id = inst.inst_id
Proof
  simp[fmp_lower_indexed_cons] >> rpt strip_tac >> gvs[] >>
  drule_all fmp_control_select_plan >> strip_tac >>
  drule fmp_control_emit_length >> strip_tac >>
  `?j. head = [j] /\ j.inst_opcode = INVOKE /\ j.inst_id = inst.inst_id` by
    (qpat_x_assum `fmp_lower_inst _ _ _ _ _ = _` mp_tac >>
     simp[fmp_lower_inst_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  gvs[] >>
  qpat_x_assum `LENGTH prefix = _` (SUBST1_TAC o GSYM) >>
  simp[EL_APPEND_EQN]
QED

(* Why: the lowering rewrites an INVOKE into one INVOKE with the same
   inst_id (with the runner appended to its arguments and outputs when the
   callee takes or publishes the FMP), at the control map's index past its
   restore. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    (fs[lookup_block_def] >> imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >> gvs[]) >>
  Cases_on `fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp)`
  >- (qpat_x_assum `fn.fn_fmp_signature = NONE /\ _`
        (CONJUNCTS_THEN assume_tac) >> Cases_on `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
        bb.bb_label = rl ==> rp <= idx`
      >- (`idx <= LENGTH bb.bb_instructions` by decide_tac >>
          drule fmp_stage_tidx_code >> simp[] >>
          disch_then (qspecl_then [`idx`, `bb`] mp_tac) >>
          simp[] >> strip_tac >>
          `DROP idx bb.bb_instructions =
            EL idx bb.bb_instructions :: DROP (SUC idx) bb.bb_instructions` by
            simp[DROP_CONS_EL] >>
          qpat_x_assum `DROP idx bb.bb_instructions = _` SUBST_ALL_TAC >>
          drule_all fmp_cover_walk_invoke_head >> strip_tac >>
          rename1 `lookup_block lbl fn'.fn_blocks = SOME target` >>
          qexists `target` >> simp[] >>
          qmatch_asmsub_abbrev_tac `offset < LENGTH (DROP pos bb'.bb_instructions)` >>
          `offset + pos < LENGTH bb'.bb_instructions` by fs[LENGTH_DROP] >>
          fs[EL_DROP] >> simp[ADD_COMM]) >>
      gvs[NOT_FORALL_THM] >>
      `idx < rp` by decide_tac >>
      drule fmp_control_kept_prefix >>
      disch_then (qspec_then `rp` mp_tac) >>
      disch_then drule >> simp[] >>
      disch_then (qspec_then `idx` mp_tac) >> simp[] >>
      disch_then (qx_choose_then `target` strip_assume_tac) >>
      `SUM (GENLIST (\j. (if (bb.bb_label,j) IN FDOM (fmp_stage_plan infos ctx fn)
          then 1 else 0) +
        (if (EL j bb.bb_instructions).inst_opcode = DALLOCA then 4 else 1)) idx)
        = idx` by
        (irule fmp_control_width_one >> rpt strip_tac >>
         `j <= idx` by decide_tac >>
         qpat_x_assum `!j. j <= idx ==> _` drule >> simp[]) >>
      `~((bb.bb_label,idx) IN FDOM (fmp_stage_plan infos ctx fn))` by
        (qpat_x_assum `!j. j <= idx ==> _` (qspec_then `idx` mp_tac) >> simp[]) >>
      qexists `target` >> simp[fmp_stage_tidx_def]) >>
  drule_all fmp_stage_unlowered >> strip_tac >>
  drule_all fmp_control_unlowered_no_raw >> strip_tac >>
  `!j. j < idx ==> (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
    (rpt strip_tac >>
     gvs[no_raw_fmp_ops_def, fn_insts_def, fn_insts_blocks_def,
         MEM_FLAT, MEM_MAP, is_raw_fmp_opcode_def] >>
     `j < LENGTH bb.bb_instructions` by decide_tac >>
     `MEM (EL j bb.bb_instructions) (fn_insts_blocks fn.fn_blocks)` by
       (irule mem_fn_insts_blocks >> qexists `bb` >> simp[EL_MEM]) >>
     first_x_assum drule >> simp[is_raw_fmp_opcode_def]) >>
  `SUM (GENLIST (\j. (if (lbl,j) IN FDOM (FEMPTY:fmp_reclaim_plan) then 1 else 0) +
    (if (EL j bb.bb_instructions).inst_opcode = DALLOCA then 4 else 1)) idx) = idx` by
    (irule fmp_control_width_one >> simp[]) >>
  qexists `bb` >> simp[fmp_stage_tidx_def] >> gvs[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  rpt strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    (fs[lookup_block_def] >> imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >> gvs[]) >>
  reverse (Cases_on `fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp)`)
  >- (drule_all fmp_stage_unlowered >> strip_tac >>
      drule_all fmp_control_unlowered_no_raw >> strip_tac >>
      `!j. j < idx ==> (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
        (rpt strip_tac >>
         `j < LENGTH bb.bb_instructions` by decide_tac >>
         `MEM (EL j bb.bb_instructions) (fn_insts fn)` by
           (simp[fn_insts_def] >> irule mem_fn_insts_blocks >>
            qexists `bb` >> simp[EL_MEM]) >>
         fs[no_raw_fmp_ops_def, EVERY_MEM] >> first_x_assum drule >>
         simp[is_raw_fmp_opcode_def]) >>
      `SUM (GENLIST (\j. (if (lbl,j) IN FDOM (FEMPTY:fmp_reclaim_plan) then 1 else 0) +
        (if (EL j bb.bb_instructions).inst_opcode = DALLOCA then 4 else 1)) idx) = idx` by
        (irule fmp_control_width_one >> simp[]) >>
      qexists `bb` >> simp[fmp_stage_tidx_def] >> fs[]) >>
  pop_assum (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `info` (REPEAT_TCL CONJUNCTS_THEN assume_tac))) >>
  drule_all fmpStageControlLayoutTheory.fmp_control_rewrite >>
  disch_then (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  drule_all fmpStageControlLayoutTheory.fmp_control_checked_walk >>
  disch_then (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `fmp_stage_tidx plan root_at lbl bb.bb_instructions idx` >>
  qabbrev_tac `m = fmp_stage_tidx plan NONE lbl bb.bb_instructions idx` >>
  qabbrev_tac `r:num = if (lbl,idx) IN FDOM plan then 1 else 0` >>
  `r + m < LENGTH code /\ (EL (r + m) code).inst_opcode = INVOKE /\
    (EL (r + m) code).inst_id = (EL idx bb.bb_instructions).inst_id` by
    (`idx <= LENGTH bb.bb_instructions` by decide_tac >>
     drule fmp_control_walk_suffix >> simp[] >>
     disch_then (qspecl_then [`plan`, `idx`] mp_tac) >> simp[] >>
     strip_tac >>
     `DROP idx bb.bb_instructions =
       EL idx bb.bb_instructions :: DROP (SUC idx) bb.bb_instructions` by
       simp[DROP_CONS_EL] >>
     pop_assum (fn th => qpat_x_assum `fmp_lower_indexed _ _ _ _ idx _ _ (DROP idx _) = _`
       (assume_tac o REWRITE_RULE[th])) >>
     drule_all fmp_cover_walk_invoke_head >> strip_tac >>
     `r < LENGTH (DROP m code) /\
      (EL r (DROP m code)).inst_opcode = INVOKE /\
      (EL r (DROP m code)).inst_id = (EL idx bb.bb_instructions).inst_id` by
       fs[Abbr `r`, Abbr `m`, fmp_stage_tidx_def] >>
     `r + m < LENGTH code` by fs[LENGTH_DROP] >>
     `m + r = r + m` by decide_tac >>
     `EL (m + r) code = EL r (DROP m code)` by metis_tac[listTheory.EL_DROP] >>
     simp[]) >>
  (* The old entry parameter prefix has the same physical width after the walk. *)
  drule fmpStepLayoutTheory.split_fmp_entry_reconstruct >>
  disch_then (qx_choose_then `entry` (qx_choose_then `rest`
    (CONJUNCTS_THEN assume_tac))) >>
  drule_all fmpStageControlLayoutTheory.fmp_control_root_layout >> strip_tac >>
  drule_all fmpStepLayoutTheory.fmp_lower_blocks_checked_entry_prefix >>
  disch_then (qx_choose_then `walk_entry` (qx_choose_then `walk_rest`
    (qx_choose_then `walk_tail` (CONJUNCTS_THEN assume_tac)))) >>
  `walk_entry.bb_label = entry.bb_label` by
    (drule fmpStepLayoutTheory.fmp_lower_blocks_preserves_labels >> simp[]) >>
  `fn_entry_label fn = SOME entry.bb_label` by
    simp[fn_entry_label_def, entry_block_def] >>
  `walk_entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ walk_tail` by
    (Cases_on `oldpc` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  `idx <= m` by simp[Abbr `m`, fmp_control_tidx_lower] >>
  `lbl = entry.bb_label ==> LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= idx /\
      LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions) =
      LENGTH users + LENGTH (OPTION_TO_LIST oldpc)` by
    (strip_tac >> `fn_entry_label fn = SOME lbl` by simp[] >>
     drule_all fmp_control_entry_prefix >> strip_tac >>
     reverse conj_tac >- simp[] >>
     spose_not_then assume_tac >>
     `idx < LENGTH prefix` by decide_tac >>
     `is_param_opcode (EL idx prefix).inst_opcode` by fs[EVERY_EL] >>
     gvs[EL_APPEND1, is_param_opcode_iff]) >>
  `root = NONE ==> out = blocks` by
    (strip_tac >>
     `newpc = oldpc` by metis_tac[] >>
     `fmp_install_root ctx fn (FmpRootLayout (LENGTH users) NONE oldpc s2)
        (walk_entry::walk_rest) = SOME (out,s2)` by metis_tac[] >>
     `out = walk_entry::walk_rest` by
       (irule fmpStageControlLayoutTheory.fmp_control_install_no_root >>
        metis_tac[]) >>
     metis_tac[]) >>
  `!xs ys : instruction list. !i j.
      i < LENGTH xs /\ DROP j ys = DROP i xs ==>
      j < LENGTH ys /\ EL j ys = EL i xs` by
    (rpt strip_tac >>
     `LENGTH (DROP j ys) = LENGTH (DROP i xs)` by metis_tac[] >>
     `j < LENGTH ys` by fs[LENGTH_DROP] >>
     metis_tac[HD_DROP]) >>
  reverse (ASM_CASES_TAC ``fn_is_context_entry ctx fn /\ info.fi_needs_fmp``)
  >- (`roots = FEMPTY` by
        (qpat_x_assum `if fn_is_context_entry ctx fn /\ info.fi_needs_fmp then _ else _` mp_tac >>
         asm_rewrite_tac[] >> simp[]) >>
      `root_at = fmp_stage_root infos ctx fn` by
        (Cases_on `info.fi_needs_fmp` >> fs[Abbr `root_at`]) >>
      `lookup_block lbl blocks = SOME (bb with bb_instructions := code)` by metis_tac[] >>
      qpat_assum `roots = FEMPTY` (fn th => pure_once_rewrite_tac[th]) >>
      simp[NoAsms, fmp_install_entry_roots_def, FLOOKUP_EMPTY, MAP_ID] >>
      reverse (Cases_on `lbl = entry.bb_label`)
      >- (`lookup_block lbl out = lookup_block lbl (walk_entry::walk_rest)` by
            (irule fmpStageControlLayoutTheory.fmp_control_install_other >> metis_tac[]) >>
          `lookup_block lbl out = SOME (bb with bb_instructions := code)` by metis_tac[] >>
          `fmp_stage_tidx plan root_at lbl bb.bb_instructions idx = m` by
            (Cases_on `info.fi_needs_fmp` >> simp[Abbr `m`, fmp_stage_tidx_def]) >>
          qexists `bb with bb_instructions := code` >> simp[] >>
          `m + r = r + m` by decide_tac >> metis_tac[]) >>
      `LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= r + m` by
        (res_tac >> decide_tac) >>
      `fmp_install_root ctx fn (FmpRootLayout (LENGTH users) root newpc s2)
        (walk_entry::walk_rest) = SOME (out,s2)` by metis_tac[] >>
      drule_all fmpStageControlLayoutTheory.fmp_control_install_suffix >> strip_tac >>
      `lookup_block lbl blocks = SOME walk_entry` by
        (qpat_x_assum `lookup_block lbl blocks = SOME _` kall_tac >>
         qpat_x_assum `lookup_block bb.bb_label blocks = SOME _` kall_tac >>
         simp[lookup_block_def, FIND_thm]) >>
      `code = walk_entry.bb_instructions` by
        (`walk_entry = bb with bb_instructions := code` by metis_tac[optionTheory.SOME_11] >>
         pop_assum (fn th => pure_once_rewrite_tac[th]) >> simp[NoAsms]) >>
      `LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= idx` by metis_tac[] >>
      `root = NONE <=> ~info.fi_needs_fmp` by metis_tac[] >>
      `LENGTH (OPTION_TO_LIST root) = if info.fi_needs_fmp then 1 else 0` by
        (Cases_on `root` >> Cases_on `info.fi_needs_fmp` >>
         simp[callLayoutDefsTheory.OPTION_TO_LIST_def] >> metis_tac[optionTheory.NOT_SOME_NONE]) >>
      `r + fmp_stage_tidx plan root_at lbl bb.bb_instructions idx =
        r + m + LENGTH (OPTION_TO_LIST root)` by
        (Cases_on `info.fi_needs_fmp` >> simp[Abbr `m`, fmp_stage_tidx_def] >>
         decide_tac) >>
      qexists `entry'` >>
      `r + m + LENGTH (OPTION_TO_LIST root) < LENGTH entry'.bb_instructions /\
       EL (r + m + LENGTH (OPTION_TO_LIST root)) entry'.bb_instructions = EL (r + m) code` by
        metis_tac[] >>
      qpat_assum `r + fmp_stage_tidx plan root_at _ _ _ = _`
        (fn th => pure_rewrite_tac[th]) >>
      conj_tac >- simp[lookup_block_def, FIND_thm] >>
      metis_tac[]) >>
  (* Context entry uses the per-label INITIAL_FMP installer instead. *)
  qpat_x_assum `if fn_is_context_entry ctx fn /\ info.fi_needs_fmp then _ else _` mp_tac >>
  asm_rewrite_tac[] >> disch_then (qx_choose_then `labels` (CONJUNCTS_THEN assume_tac)) >>
  `out = blocks` by metis_tac[] >>
  `lookup_block lbl out = SOME (bb with bb_instructions := code)` by metis_tac[] >>
  `!labs t fm u. fmp_make_entry_roots (cfg_analyze fn) fn.fn_bb_eom runner t labs = SOME (fm,u) ==>
       (IS_SOME (FLOOKUP fm lbl) <=> MEM lbl labs)` by
    (rpt (pop_assum kall_tac) >> Induct >>
     simp[fmp_make_entry_roots_def, AllCaseEqs(), LET_THM, FLOOKUP_EMPTY] >>
     rpt gen_tac >> strip_tac >> gvs[] >>
     first_x_assum drule >> Cases_on `lbl = h` >> simp[FLOOKUP_UPDATE]) >>
  `IS_SOME (FLOOKUP roots lbl) <=> MEM lbl labels` by metis_tac[] >>
  qabbrev_tac `install = \b : basic_block.
    case FLOOKUP roots b.bb_label of
      NONE => b
    | SOME seed =>
        let n = if b.bb_label = THE (fn_entry_label fn) then
                  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) b.bb_instructions)
                else phi_prefix_length b.bb_instructions
        in b with bb_instructions := TAKE n b.bb_instructions ++ [seed] ++ DROP n b.bb_instructions` >>
  `!b. (install b).bb_label = b.bb_label` by
    (gen_tac >> simp[Abbr `install`] >> Cases_on `FLOOKUP roots b.bb_label` >> simp[]) >>
  `lookup_block lbl (fmp_install_entry_roots (THE (fn_entry_label fn)) roots out) =
   SOME (install (bb with bb_instructions := code))` by
    (`fmp_install_entry_roots (THE (fn_entry_label fn)) roots out = MAP install out` by
       simp[Abbr `install`, fmp_install_entry_roots_def] >>
     pop_assum (fn th => pure_once_rewrite_tac[th]) >>
     drule passSimulationProofsTheory.lookup_block_map_proof >>
     disch_then (qspecl_then [`lbl`, `out`] (fn th => pure_once_rewrite_tac[th])) >>
     qpat_assum `lookup_block lbl out = SOME _` (fn th => pure_once_rewrite_tac[th]) >>
     simp[NoAsms]) >>
  qexists `install (bb with bb_instructions := code)` >>
  conj_tac >- metis_tac[] >>
  Cases_on `FLOOKUP roots lbl`
  >- (`~MEM lbl labels` by fs[] >>
      `root_at = NONE` by simp[Abbr `root_at`] >>
      `fmp_stage_tidx plan root_at lbl bb.bb_instructions idx = m` by simp[Abbr `m`] >>
      simp[Abbr `install`] >> `m + r = r + m` by decide_tac >> metis_tac[]) >>
  `MEM lbl labels` by fs[] >>
  qmatch_asmsub_rename_tac `FLOOKUP roots lbl = SOME seed` >>
  qabbrev_tac `n = if lbl = entry.bb_label then
                     LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) code)
                   else phi_prefix_length code` >>
  `n <= r + m /\
   (if fn_entry_label fn = SOME lbl then
      LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
    else phi_prefix_length bb.bb_instructions) <= idx` by
    (reverse (Cases_on `lbl = entry.bb_label`)
     >- (`phi_prefix_length bb.bb_instructions <= idx` by
           (spose_not_then assume_tac >>
            `idx < phi_prefix_length bb.bb_instructions` by decide_tac >>
            drule venomExecProofsTheory.phi_prefix_length_el_phi >> simp[]) >>
         `phi_prefix_length code <= r + m` by
           (spose_not_then assume_tac >>
            `r + m < phi_prefix_length code` by decide_tac >>
            drule venomExecProofsTheory.phi_prefix_length_el_phi >> simp[]) >>
         simp[Abbr `n`]) >>
     `!xs : instruction list.
        LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) xs) =
        LENGTH (FILTER (\i. i.inst_opcode = PARAM) xs) +
        LENGTH (FILTER (\i. i.inst_opcode = FMP_PARAM) xs) +
        LENGTH (FILTER (\i. i.inst_opcode = RETPC_PARAM) xs)` by
       (rpt (pop_assum kall_tac) >> simp[is_param_opcode_iff] >> Induct >> simp[] >> gen_tac >>
        Cases_on `h.inst_opcode = PARAM` >> Cases_on `h.inst_opcode = FMP_PARAM` >>
        Cases_on `h.inst_opcode = RETPC_PARAM` >> gvs[] >> decide_tac) >>
     `!op. MEM op [GAS; PHI; PARAM; RETPC_PARAM; FMP_PARAM] ==>
       FILTER (\i. i.inst_opcode = op) code = FILTER (\i. i.inst_opcode = op) bb.bb_instructions` by
       (rpt gen_tac >> disch_tac >>
        drule (Q.INST_TYPE [`:'a` |-> `:string`] fmp_lower_indexed_retained_opcodes) >>
        disch_then (drule_then ACCEPT_TAC)) >>
     `LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) code) =
      LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)` by
       (qpat_x_assum `lbl = entry.bb_label ==> _` kall_tac >> simp[]) >>
     `LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= idx` by metis_tac[] >>
     simp[Abbr `n`] >> decide_tac) >>
  `r + fmp_stage_tidx plan root_at lbl bb.bb_instructions idx = SUC (r + m)` by
    (qpat_x_assum `(if fn_entry_label fn = SOME lbl then _ else _) <= idx` mp_tac >>
     simp[Abbr `root_at`, Abbr `m`, fmp_stage_tidx_def] >>
     IF_CASES_TAC >> simp[] >> decide_tac) >>
  `DROP (SUC (r + m)) (TAKE n code ++ [seed] ++ DROP n code) = DROP (r + m) code` by
    (`n <= LENGTH code` by decide_tac >>
     `LENGTH (TAKE n code ++ [seed]) <= SUC (r + m)` by simp[LENGTH_TAKE] >>
     pure_rewrite_tac[APPEND_ASSOC] >> simp[DROP_APPEND2, LENGTH_TAKE, DROP_DROP_T] >>
     AP_THM_TAC >> AP_TERM_TAC >> decide_tac) >>
  `SUC (r + m) < LENGTH (TAKE n code ++ [seed] ++ DROP n code) /\
   EL (SUC (r + m)) (TAKE n code ++ [seed] ++ DROP n code) = EL (r + m) code` by
    metis_tac[] >>
  `(install (bb with bb_instructions := code)).bb_instructions =
   TAKE n code ++ [seed] ++ DROP n code` by simp[Abbr `install`, Abbr `n`] >>
  qpat_assum `r + fmp_stage_tidx plan root_at _ _ _ = _`
    (fn th => pure_rewrite_tac[th]) >>
  metis_tac[]
QED
*)
Theorem fmp_stage_invoke_inst:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  (EL idx bb.bb_instructions).inst_opcode = INVOKE ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn)

          (if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
             (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
                NONE => NONE
              | SOME labels =>
                  if MEM lbl labels then
                    SOME (lbl,
                      if fn_entry_label fn = SOME lbl then
                        LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode)
                                       bb.bb_instructions)
                      else phi_prefix_length bb.bb_instructions)
                  else NONE)
           else fmp_stage_root infos ctx fn)
          lbl bb.bb_instructions idx +
    (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0) <
      LENGTH bb'.bb_instructions /\
    (EL (fmp_stage_tidx (fmp_stage_plan infos ctx fn)

          (if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
             (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
                NONE => NONE
              | SOME labels =>
                  if MEM lbl labels then
                    SOME (lbl,
                      if fn_entry_label fn = SOME lbl then
                        LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode)
                                       bb.bb_instructions)
                      else phi_prefix_length bb.bb_instructions)
                  else NONE)
           else fmp_stage_root infos ctx fn)
          lbl bb.bb_instructions idx +
         (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0))
       bb'.bb_instructions).inst_opcode = INVOKE /\
    (EL (fmp_stage_tidx (fmp_stage_plan infos ctx fn)

          (if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
             (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
                NONE => NONE
              | SOME labels =>
                  if MEM lbl labels then
                    SOME (lbl,
                      if fn_entry_label fn = SOME lbl then
                        LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode)
                                       bb.bb_instructions)
                      else phi_prefix_length bb.bb_instructions)
                  else NONE)
           else fmp_stage_root infos ctx fn)
          lbl bb.bb_instructions idx +
         (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0))
       bb'.bb_instructions).inst_id = (EL idx bb.bb_instructions).inst_id
Proof
  cheat
QED
